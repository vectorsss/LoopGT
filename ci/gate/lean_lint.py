"""Lean lint: what a pull request under the strict rules may not write in Lean.

Building Lean code runs it. A Lean file can run code while it is elaborated,
change how the files after it are read, or switch off the kernel's check.
CI builds a pull request on a runner whose token can only read, but the
audit's verdict comes from that runner too, so code that runs during the
build could forge it (``docs/ci.md``, "Lean lint"). This check runs in the
gate, which builds nothing, and reads as text every ``.lean`` file that a
pull request adds or changes. It finds:

*   a file that is no module: whose first token is not ``module``
    (``lean_imports.is_module``). In a module, Lean runs a definition of
    the file while it elaborates only if it is marked ``meta``, which is
    banned with the commands that make one (``simproc_decl`` and its
    relatives), or if a tactic evaluates it, such as ``plausible``, which
    is banned too; in a file that is no module, a definition can run, such
    as a tactic that the file gives ``aesop`` as a rule
    (``aesop (add safe tactic t)``);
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
    ``attribute [...]``. ``aesop`` is not among them: its rule builder
    ``tactic`` makes a definition of the file a tactic that runs whenever
    ``aesop`` is called, and no Lean file of the repository uses the
    attribute. And a list of attributes that holds a comment, a string, a
    quote or a name in ``«»``: one of those could hide a ``]`` or a ``,``
    from this lint, where Lean ends the list or an item;
*   what no Lean file of the repository holds, whoever writes it
    (``refusals``).

``sorry`` passes: the audit reports a target that rests on it, and a claim
that is rejected may keep an unfinished proof.

Where a word counts
===================

Lean reads a file as tokens, and a word counts wherever Lean may start a
token: everywhere but inside a name. A name starts with an ASCII letter,
``_`` or a letter-like character and goes on with those, ASCII digits,
``'``, ``!``, ``?`` and subscripts (``isIdFirst`` and ``isIdRest`` of Lean
v4.36). So a word right after a number (``0run_cmd``, ``0xAmacro``,
``1_000axiom``), a character literal (``'x'run_cmd``), the end of a string
or a raw string (``r#"a"##eval``), or any character that no name holds
counts: Lean ends the literal there and reads the word as the next token.
A command that starts with ``#`` counts wherever it stands, since no name
holds a ``#``.

This lint takes a word for the end of a name only after a letter, ``_`` or
a letter-like character, in a run of characters of names that starts with
one of them. So it also finds a word in some names that Lean reads whole,
such as ``x1run_cmd`` or ``f'axiom``: such a name is renamed, as a comment
that names a banned word is reworded. After ``set_option`` and
``attribute`` it skips whitespace and comments as Lean does, and it reads
the name of an option with its parts in ``«»``.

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
*   an option of ``FILE_READING_OPTIONS``, in ``set_option``, at any value:
    an option of a linter of Mathlib that reads files while the file is
    elaborated, or one that switches such a linter on with others,
    ``linter.all`` and Mathlib's set ``linter.mathlibStandardSet``;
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
*   in a pull request of the owner's that is not staged and whose branch
    starts with ``seal/`` (``SEAL_BRANCH_PREFIX``): ``auto-setup`` and
    ``auto-challenge`` deliver the same files there, without ``auto-paper``.
    ``seal-claim`` and ``seal-solutions`` deliver there too, and change no
    Lean file;
*   in a challenge's calibration, ``Calibration.lean`` and the proofs in
    ``Calibration/``, and in its certificate module, ``Certificate.lean``,
    in every part of every pull request, a pull request that is not staged
    included.

``decide +kernel`` passes: the kernel evaluates the decision, as it checks
any proof, and the audit sees no axiom but the standard ones. What
``native_decide`` and ``decide +native`` rest on, ``Lean.ofReduceBool``,
trusts the compiler instead, and the words ``native``, ``native_decide``
and ``ofReduceBool`` are banned.

A seal pins what a file imports, not what its code reads while it is
elaborated, so code that runs there is refused wherever agents wrote it.
Elsewhere under the owner's rules, in the owner's own stage, ``manual``,
and in the owner's pull request that is not staged and on no ``seal/``
branch, the refusals above fail it too, and the other findings are only
reported: the owner reviews that work, and what it runs.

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

# What agents write for a challenge, which every rule lints strictly: its
# calibration, the statements and the folder of their proofs
# (``loopgt.core.challenges``), and its certificate module
# (``loopgt.records.lean_certificates``).
_CALIBRATION = re.compile(
    r'/Challenges/[^/]+/(?:Calibration(?:\.lean$|/)|Certificate\.lean$)')
# The branches on which the owner's pipelines deliver a pull request alone,
# as they name them (``loopgt.pipelines.delivery.SEAL_PREFIX``); a test
# compares them.
SEAL_BRANCH_PREFIX = 'seal/'

BANNED = ('axiom', 'unsafe', 'extern', 'implemented_by', 'native',
          'native_decide', 'ofReduceBool', 'ofReduceNat', 'reduceBool',
          'reduceNat', 'trustCompiler', 'sorryAx', 'macro', 'macro_rules',
          'elab', 'elab_rules', 'syntax', 'notation', 'infix', 'infixl',
          'infixr', 'prefix', 'postfix', 'binder_predicate', 'run_cmd',
          'run_tac', 'run_elab', 'run_meta', 'by_elab', 'initialize',
          'builtin_initialize', 'simproc', 'dsimproc', 'meta', 'simproc_decl',
          'dsimproc_decl', 'cbv_simproc', 'cbv_simproc_decl',
          'set_library_suggestions', 'aux_def', 'test_extern', 'plausible',
          'slim_check')
# Terms and tactics that read a file while they elaborate (module
# docstring, "What a file rests on").
FILE_READERS = ('include_str', 'bv_check', 'bv_decide', 'bv_decide?')
# Options of linters of Mathlib that read files, and the options that
# switch them on with others: all linters, and Mathlib's standard set,
# which holds ``linter.style.header``.
FILE_READING_OPTIONS = ('linter.minImports', 'linter.directoryDependency',
                        'linter.style.header', 'linter.docPrime', 'linter.all',
                        'linter.mathlibStandardSet')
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
    'trans', 'congr', 'continuity', 'measurability', 'grind', 'deprecated',
    'inherit_doc', 'nolint', 'elab_as_elim', 'match_pattern',
    'induction_eliminator', 'cases_eliminator'
})

# The characters of Lean's names (``isIdFirst`` and ``isIdRest`` of Lean
# v4.36, in ``Init/Meta/Defs.lean``): a name starts with an ASCII letter,
# "_" or a letter-like character, and goes on with those, ASCII digits, "'",
# "!", "?" and subscripts. Letter-like: Greek but λ, Π and Σ, Coptic,
# Greek Extended, the block of letter-like symbols, the mathematical
# alphanumeric letters, and Latin-1 and Latin Extended-A letters but × and
# ÷.
_LETTER_LIKE = ('\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1\u03a2'
                '\u03a4-\u03a9\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f'
                '\U0001d49c-\U0001d59f\u00c0-\u00d6\u00d8-\u00f6'
                '\u00f8-\u017f')
_SUBSCRIPTS = '\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c'
_FIRST = f'A-Za-z_{_LETTER_LIKE}'
_REST = f"{_FIRST}0-9'!?{_SUBSCRIPTS}"
_IS_FIRST = re.compile(f'[{_FIRST}]')
_IS_REST = re.compile(f'[{_REST}]')
# Where a name ends: no character of a name follows.
_END = f'(?![{_REST}])'


def _words(words: Sequence[str]) -> re.Pattern:
    """Finds words, the longest first, where a name would end after them."""
    found = '|'.join(
        re.escape(word) for word in sorted(words, key=len, reverse=True))
    return re.compile(f'({found}){_END}')


_BANNED = _words(BANNED)
_DECLARING = re.compile(f'((?:register|declare)_[{_REST}]+)')
_FILE_READER = _words(FILE_READERS)
# No name holds "#": a command that starts with it counts anywhere.
_HASH_COMMAND = re.compile(f'(#[{_FIRST}][{_REST}]*)')
_SET_OPTION = _words(('set_option',))
_ATTRIBUTE = _words(('attribute',))
_ATTRIBUTES_OPEN = re.compile(r'@\[')
# A part of a name: in «», or plain.
_NAME_PART = re.compile(f'«([^»]*)»|([{_FIRST}][{_REST}]*)')
# What a list of attributes may not hold (module docstring): what starts a
# comment, a string, a character, a name in «» or a quoted name.
_UNREAD = re.compile('--|/-|["\'«`]')
_ATTRIBUTE_NAME = re.compile(r'[\w.]+')
_OPENING = {'[': ']', '(': ')', '{': '}'}


def _line(text: str, at: int) -> int:
    return text.count('\n', 0, at) + 1


def _starts_token(text: str, position: int) -> bool:
    """Whether Lean may start a token at a position (module docstring,
    "Where a word counts"): not inside a name, which a letter, "_" or a
    letter-like character starts."""
    if position == 0 or not _IS_FIRST.fullmatch(text[position - 1]):
        return True
    start = position - 1
    while start > 0 and _IS_REST.fullmatch(text[start - 1]):
        start -= 1
    return not _IS_FIRST.fullmatch(text[start])


def _counted(pattern: re.Pattern, text: str) -> list[re.Match]:
    """Lists the matches of a pattern that stand where Lean may start a
    token (``_starts_token``)."""
    return [
        match for match in pattern.finditer(text)
        if _starts_token(text, match.start())
    ]


def _name_at(text: str, position: int) -> str:
    """Reads a Lean name at a position.

    Returns:
        Its parts joined by dots, without the «» of a part that has them;
        '' if no name starts there.
    """
    parts = []
    while True:
        match = _NAME_PART.match(text, position)
        if match is None:
            break
        parts.append(match[1] if match[1] is not None else match[2])
        position = match.end()
        if not text.startswith('.', position):
            break
        position += 1
    return '.'.join(parts)


def _options(text: str) -> list[tuple[int, str]]:
    """Lists the options that ``set_option`` sets, past whitespace and
    comments, as Lean reads them, each with where its command starts."""
    found = []
    for match in _counted(_SET_OPTION, text):
        name = _name_at(text, lean_imports.skip(text, match.end()))
        if name:
            found.append((match.start(), name))
    return found


def _attribute_lists(text: str) -> list[tuple[int, int]]:
    """Lists where each list of attributes starts, ``@[`` or ``attribute``
    and its ``[`` past whitespace and comments, and where its content
    starts."""
    found = [(match.start(), match.end())
             for match in _ATTRIBUTES_OPEN.finditer(text)]
    for match in _counted(_ATTRIBUTE, text):
        position = lean_imports.skip(text, match.end())
        if text.startswith('[', position):
            found.append((match.start(), position + 1))
    return sorted(found)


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
    """Whether an option sets a linter that reads files
    (``FILE_READING_OPTIONS``)."""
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
        'file while it elaborates' for match in _counted(_FILE_READER, text)
    ]
    found += [
        f'line {_line(text, position)}: the option "{name}", which sets a '
        'linter of Mathlib that reads files, at any value'
        for position, name in _options(text)
        if _reads_files(name)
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
    if not lean_imports.is_module(text):
        found.append('the file does not start with "module": outside a '
                     'module, a definition of the file can run while it is '
                     'elaborated')
    for pattern in (_BANNED, _DECLARING):
        found += [
            f'line {_line(text, match.start())}: "{match[1]}"'
            for match in _counted(pattern, text)
        ]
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
    for position, name in _options(text):
        if (name not in OPTIONS and not name.startswith(OPTION_PREFIXES) and
                not _reads_files(name)):
            found.append(f'line {_line(text, position)}: the option "{name}"')
    for start, content in _attribute_lists(text):
        inside = _bracketed(text, content)
        if _UNREAD.search(inside):
            found.append(f'line {_line(text, start)}: a list of attributes '
                         'that holds a comment, a string, a quote or a name '
                         'in «», which this lint does not read')
            continue
        for item in _items(inside):
            name = _attribute(item)
            if name not in ATTRIBUTES:
                found.append(f'line {_line(text, start)}: the attribute '
                             f'"{name}"')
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


def _delivered_alone(segment: stages.Segment) -> bool:
    """Whether a segment is a pull request that is not staged, on a branch
    on which the owner's pipelines deliver alone (``SEAL_BRANCH_PREFIX``)."""
    return not segment.kind and segment.rules.branch.startswith(
        SEAL_BRANCH_PREFIX)


def lints_strictly(segment: stages.Segment) -> bool:
    """Whether every finding fails a segment: one under the strict rules, a
    stage that a pipeline committed, or a pull request that a pipeline
    delivered alone, on a ``seal/`` branch. Agents wrote the Lean files of
    the last two (module docstring)."""
    return (segment.rules.strict or segment.kind in stages.PIPELINE_KINDS or
            _delivered_alone(segment))


def _report(found: dict[str, list[str]], segment: stages.Segment) -> str:
    strict = lints_strictly(segment)
    lines = [f'Lean files of a pull request under {segment.rules}.']
    if strict and not segment.rules.strict:
        what = ('A pipeline delivered this pull request on a branch that '
                f'starts with "{SEAL_BRANCH_PREFIX}"'
                if _delivered_alone(segment) else
                'A pipeline committed this stage')
        lines.append(f'{what} and agents wrote its Lean files, so they are '
                     'linted under the strict rules.')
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
    calibration or certificate module that a segment adds or changes under
    the owner's rules: a Modeler and a Prover wrote them, so they fail the
    segment whatever its rules (``docs/ci.md``, "Lean lint"). Where every
    finding fails the segment (``lints_strictly``), its report fails on them
    already."""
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
        'FAIL: agents wrote these files of a calibration or a certificate '
        'module, which are linted under the strict rules in every part of '
        'every pull request:'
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
