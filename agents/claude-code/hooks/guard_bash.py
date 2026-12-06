"""How the hook ``guard_frozen.py`` reads a Bash command.

``analyse`` splits a command into simple commands, as far as the shell
shows them, and finds what each writes and which of the hook's commands it
runs: ``freeze lock``, ``seal``, ``unseal``, ``attest``, ``revoke`` and
``migrate-seals``. It reads a command where the shell runs one:

*   after a reserved word such as ``then``, and behind a command that runs
    another, such as ``timeout 600``, ``uv run`` or ``sudo -u <user>``,
    taking every word in its reach for the start of the command, so that an
    option's value is never taken for it alone;
*   in ``bash -c``, ``eval``, ``watch``, and ``find -exec``, ``-execdir``,
    ``-ok`` and ``-okdir``;
*   in a command substitution, ``$(...)`` or backticks, also in double
    quotes and in a here-document whose delimiter is not quoted;
*   in the here-document or here-string that a shell reads its commands
    from: ``bash``, ``sh``, ``zsh``, ``dash`` or ``ksh`` with no script and
    no ``-c``, or with ``-s``;
*   in Python: ``-m loopgt``, in any spelling of the options, ``-m runpy
    loopgt``, a script that is the package's folder, its ``__main__.py`` or
    ``freeze.py``, and code, from ``-c`` or from the here-document or
    here-string that Python reads, that names the package and one of the
    commands, as a quoted word or as a command line (``code_actions``).

Text that only names a command, such as an argument of ``echo`` or
``grep`` or a commit message, runs nothing, and passes. A form that this
module does not read runs unseen, as any script can: the launcher, which
voids a run that changes a protected file, is what counts.
"""

import os
import pathlib
import re
import shlex
from typing import NamedTuple

# The commands that the hook stops, by the words that run them.
LOCK = 'freeze lock'
UNSEAL = 'unseal'
SEAL = 'seal'
ATTEST = 'attest'
REVOKE = 'revoke'
# Transitional: removed in PR C, with the command.
MIGRATE = 'migrate-seals'
# The owner's commands on seals: blocked in every session.
OWNER_COMMANDS = (UNSEAL, SEAL, ATTEST, REVOKE, MIGRATE)

_OPERATOR_CHARS = frozenset('();<>|&')
# Redirections that write their target.
_WRITE_REDIRECTIONS = frozenset({'>', '>>', '>|', '&>', '&>>', '<>'})
_HERE_STRING = '<<<'
# Words of the shell after which a command starts, and commands that run a
# command among their operands, after options, values and durations.
_RESERVED = frozenset(
    {'!', '{', 'then', 'do', 'else', 'elif', 'if', 'while', 'until', 'coproc'})
_PREFIXES = frozenset({
    'sudo', 'doas', 'env', 'command', 'builtin', 'nohup', 'time', 'exec',
    'nice', 'ionice', 'chrt', 'taskset', 'xargs', 'timeout', 'gtimeout',
    'stdbuf', 'caffeinate', 'flock', 'uv', 'uvx', 'poetry', 'pipenv', 'pdm',
    'hatch', 'rye', 'pixi', 'conda', 'mamba', 'micromamba'
})
# How many words a prefix may take before its command.
_PREFIX_REACH = 8
_ASSIGNMENT = re.compile(r'[A-Za-z_][A-Za-z0-9_]*=')
_PACKAGE = 'loopgt'
_FREEZE_SCRIPT = 'freeze.py'
_RUNPY = 'runpy'
# Python's options that take a value.
_PYTHON_VALUES = frozenset('WX')
# Commands that change every file below each operand.
_REMOVING = frozenset(
    {'rm', 'rmdir', 'unlink', 'shred', 'chmod', 'chown', 'chgrp'})
# Commands that write each operand.
_WRITING = frozenset({'truncate', 'touch', 'tee'})
# Commands that write their last operand, or into it if it is a directory.
_COPYING = frozenset({'mv', 'cp', 'install', 'ln', 'rsync'})
# Commands that write their operands when given an in-place option.
_EDITING = frozenset({'sed', 'gsed', 'perl'})
# git commands that write the paths they name.
_GIT_WRITING = frozenset({'checkout', 'restore', 'reset', 'rm', 'mv', 'clean'})
_SHELLS = frozenset({'sh', 'bash', 'zsh', 'dash', 'ksh'})
# A shell's options that take a value, in the next word.
_SHELL_VALUES = frozenset({'-o', '+o', '-O', '+O', '--rcfile', '--init-file'})
# The options of ``find`` that run a command, which ``;`` or ``+`` ends.
_FIND_EXEC = frozenset({'-exec', '-execdir', '-ok', '-okdir'})
_WATCH = 'watch'
# The options of ``watch`` that take a value, in the next word.
_WATCH_VALUES = frozenset({'-n', '--interval', '-q', '--equexit'})
# The commands that this module reads, by their names, besides Python.
_JUDGED = (frozenset({_PACKAGE, _FREEZE_SCRIPT, 'git', 'eval', 'find', _WATCH})
           | _REMOVING | _WRITING | _COPYING | _EDITING | _SHELLS | _PREFIXES)
_HEREDOC = re.compile(r"(?<!<)<<-?(?!<)\s*(['\"]?)([A-Za-z_][A-Za-z0-9_]*)\1")
_MAX_DEPTH = 3
# Where a shell or Python reads its commands from its standard input.
_SHELL_INPUT = 'shell'
_PYTHON_INPUT = 'python'

# The judgement by text, for a command that cannot be split into words.
_ACTION_TEXT = re.compile(r'(freeze(?:\.py)?\s+lock)|\b(unseal)\b|'
                          r'(?:\b|(?<=-m))loopgt\s+(seal|attest|revoke|'
                          r'migrate-seals)(?![\w-])')
# What Python code names: the package, and a command as a quoted word that
# is an argument, as in a command line ``['loopgt', 'unseal', ...]``.
_CODE_PACKAGE = re.compile(r'\bloopgt\b')
_CODE_ACTION = re.compile(r'''[\[(,]\s*(['"])(unseal|seal|attest|revoke|'''
                          r'''migrate-seals)\1''')
_CODE_LOCK = re.compile(r'''(['"])freeze\1\s*,\s*(['"])lock\2''')


class Analysis(NamedTuple):
    """What a Bash command does, as far as the shell shows it."""

    # Paths written, relative to the project root (None: outside it), each
    # with whether every file below it is written too.
    writes: list[tuple[str | None, bool]]
    # The commands that the hook stops that it runs: LOCK, UNSEAL and the
    # like.
    actions: set[str]
    # Texts of commands that write a path this module cannot resolve, or
    # that it cannot split.
    vague: list[str]


class _Simple(NamedTuple):
    """A simple command: its words, the targets of the redirections that
    write, and its here-strings."""

    words: list[str]
    targets: list[str]
    here_strings: list[str]


class _HereDocument(NamedTuple):
    """The bodies of the here-documents that a line opens."""

    line: str
    bodies: list[str]
    # Whether the shell expands each body: its delimiter is not quoted.
    expanded: list[bool]


def relative(path: str, cwd: pathlib.Path, root: pathlib.Path) -> str | None:
    """Returns ``path`` relative to the root, or None if it is outside."""
    candidate = pathlib.Path(os.path.expanduser(path))
    if not candidate.is_absolute():
        candidate = cwd / candidate
    try:
        found = pathlib.Path(os.path.realpath(candidate)).relative_to(root)
    except ValueError:
        return None
    text = found.as_posix()
    return '' if text == '.' else text


def _here_documents(command: str) -> tuple[str, list[_HereDocument]]:
    """Splits the bodies of the here-documents off a command.

    Returns:
        The command without the bodies, which are input, not commands, and
        the here-documents of each line that opens some.
    """
    kept, found, awaited = [], [], []
    for line in command.split('\n'):
        if awaited:
            delimiter, document, index = awaited[0]
            if line.strip() == delimiter:
                awaited.pop(0)
            else:
                document.bodies[index] += line + '\n'
            continue
        kept.append(line)
        opened = list(_HEREDOC.finditer(line))
        if opened:
            document = _HereDocument(line, [''] * len(opened),
                                     [not match.group(1) for match in opened])
            found.append(document)
            awaited += [(match.group(2), document, index)
                        for index, match in enumerate(opened)]
    return '\n'.join(kept), found


def _substitutions(text: str) -> list[str]:
    """The commands of the command substitutions in a text, ``$(...)`` and
    backticks, outside single quotes."""
    found, index, quote = [], 0, None
    while index < len(text):
        char = text[index]
        if char == '\\' and quote != "'":
            index += 2
            continue
        if quote == "'":
            quote = None if char == "'" else quote
        elif char == "'" and quote is None:
            quote = "'"
        elif char == '"':
            quote = None if quote == '"' else '"'
        elif char == '`':
            end = text.find('`', index + 1)
            end = len(text) if end < 0 else end
            found.append(text[index + 1:end])
            index = end
        elif text.startswith('$(', index) and not text.startswith('$((', index):
            depth, end = 1, index + 2
            while end < len(text) and depth:
                depth += {'(': 1, ')': -1}.get(text[end], 0)
                end += 1
            found.append(text[index + 2:end - 1 if not depth else end])
            index = end - 1
        index += 1
    return found


def _simple_commands(command: str) -> list[_Simple] | None:
    """Splits a command without here-document bodies into simple commands.

    Returns:
        Each simple command; None if the command cannot be split.
    """
    text = command.replace('\\\n', ' ').replace('\n', ';')
    lexer = shlex.shlex(text, posix=True, punctuation_chars=True)
    lexer.whitespace_split = True
    # A comment then reads as words of a command that writes nothing; as a
    # comment it would run to the end of the whole command.
    lexer.commenters = ''
    try:
        tokens = list(lexer)
    except ValueError:
        return None
    commands, current = [], _Simple([], [], [])
    expected = None
    for token in tokens:
        if expected is not None:
            if expected == _HERE_STRING:
                current.here_strings.append(token)
            elif expected:
                current.targets.append(token)
            expected = None
        elif token and set(token) <= _OPERATOR_CHARS:
            if '>' in token or '<' in token:
                expected = (_HERE_STRING if token == _HERE_STRING else token
                            in _WRITE_REDIRECTIONS)
            else:
                if any(current):
                    commands.append(current)
                current = _Simple([], [], [])
        else:
            current.words.append(token)
    if any(current):
        commands.append(current)
    return commands


def _judged(word: str) -> bool:
    """Whether a word names a command that this module reads."""
    name = os.path.basename(word)
    return not word.startswith('-') and (name.startswith(
        ('python', 'pypy')) or name in _JUDGED)


def _argvs(words: list[str]) -> list[list[str]]:
    """Returns the commands that a simple command may run: the command
    without assignments and reserved words, and behind a prefix such as
    ``sudo`` or ``nice -n 5`` each command that a word in its reach may
    start, so that an option's value is never taken for the command
    alone."""
    argv = list(words)
    while argv:
        if _ASSIGNMENT.match(argv[0]) or argv[0] in _RESERVED:
            argv.pop(0)
        elif argv[0] == 'function':
            del argv[:2]
        else:
            break
    if not argv or os.path.basename(argv[0]) not in _PREFIXES:
        return [argv] if argv else []
    rest = argv[1:]
    found = [
        candidate for index, word in enumerate(rest[:_PREFIX_REACH])
        if _judged(word) for candidate in _argvs(rest[index:])
    ]
    if found:
        return found
    while rest and rest[0].startswith('-'):
        rest.pop(0)
    return _argvs(rest)


def _operands(words: list[str]) -> list[str]:
    """The words that are not options, ``--`` ending the options."""
    operands, options = [], True
    for word in words:
        if options and word == '--':
            options = False
        elif not (options and word.startswith('-') and word != '-'):
            operands.append(word)
    return operands


def _in_place(words: list[str]) -> bool:
    return any(
        word.startswith('--in-place') or
        (word.startswith('-') and not word.startswith('--') and 'i' in word[1:])
        for word in words)


def _script_words(script: str, rest: list[str]) -> list[str] | None:
    """The words of the package's command line when Python runs
    ``freeze.py``, the package's folder or its ``__main__.py``, or None."""
    path = script.rstrip('/')
    name = os.path.basename(path)
    if name == _FREEZE_SCRIPT:
        return ['freeze', *rest]
    if name == _PACKAGE or (name == '__main__.py' and os.path.basename(
            os.path.dirname(path)) == _PACKAGE):
        return rest
    return None


def _module_words(module: str, rest: list[str]) -> list[str] | None:
    """The words of the package's command line when Python runs a module
    with ``-m``, or None."""
    if module.split('.')[0] != _PACKAGE:
        return None
    return (['freeze'] if module.endswith('.freeze') else []) + rest


def _python_words(rest: list[str]) -> list[str] | None:
    """The words of the package's command line that Python runs, or None:
    options read as Python reads them, ``-m`` and the values of ``-W`` and
    ``-X`` in their word or the next, ``-m runpy`` and its module, then the
    script (``_script_words``)."""
    index = 0
    while index < len(rest):
        word = rest[index]
        index += 1
        if word == '--':
            return (_script_words(rest[index], rest[index + 1:])
                    if index < len(rest) else None)
        if not word.startswith('-') or word == '-':
            return _script_words(word, rest[index:])
        if word.startswith('--'):
            index += 1 if word == '--check-hash-based-pycs' else 0
            continue
        for position, flag in enumerate(word[1:], 2):
            if flag == 'c':
                return None
            if flag != 'm' and flag not in _PYTHON_VALUES:
                continue
            value = word[position:]
            if not value:
                value = rest[index] if index < len(rest) else ''
                index += 1
            if flag != 'm':
                break
            if value == _RUNPY and index < len(rest):
                value = rest[index]
                index += 1
            return _module_words(value, rest[index:])
    return None


def _python_input(rest: list[str]) -> str | None:
    """What Python runs that is not a file or a module: the code of ``-c``,
    in its word or the next; '-' when it reads its standard input, for
    ``-`` or no script; None when it runs a script or a module."""
    index = 0
    while index < len(rest):
        word = rest[index]
        index += 1
        if word == '-':
            return '-'
        if not word.startswith('-') or word == '--':
            return None
        if word.startswith('--'):
            index += 1 if word == '--check-hash-based-pycs' else 0
            continue
        for position, flag in enumerate(word[1:], 2):
            if flag in ('c', 'm') or flag in _PYTHON_VALUES:
                value = word[position:]
                if not value:
                    value = rest[index] if index < len(rest) else ''
                    index += 1
                if flag == 'c':
                    return value
                if flag == 'm':
                    return None
                break
    return '-'


def code_actions(code: str) -> set[str]:
    """The commands of the hook's list that Python code runs, as far as its
    text shows them: code that names the package and one of the commands,
    as a quoted word in a list of arguments, as for ``runpy.run_module`` or
    ``cli.main``, or as a command line."""
    if not _CODE_PACKAGE.search(code):
        return set()
    found = {match.group(2) for match in _CODE_ACTION.finditer(code)}
    if _CODE_LOCK.search(code):
        found.add(LOCK)
    return found | text_actions(code)


def _action(argv: list[str]) -> set[str]:
    """Returns the commands of the hook's list that a command runs:
    ``LOCK`` or the owner's commands on seals."""
    name = os.path.basename(argv[0])
    rest = argv[1:]
    if name.startswith(('python', 'pypy')):
        code = _python_input(rest)
        if code not in (None, '-'):
            return code_actions(code)
        words = _python_words(rest)
        if words is None:
            return set()
    elif name == _PACKAGE:
        words = rest
    elif name == _FREEZE_SCRIPT:
        words = ['freeze'] + rest
    else:
        return set()
    operands = _operands(words)
    if operands[:2] == ['freeze', 'lock']:
        return {LOCK}
    if operands[:1] and operands[0] in OWNER_COMMANDS:
        return {operands[0]}
    return set()


def _stdin_reader(argv: list[str]) -> str | None:
    """Whether a command reads commands from its standard input: a shell
    with no script and no ``-c``, or with ``-s``, or Python with ``-`` or no
    script."""
    name = os.path.basename(argv[0])
    if name.startswith(('python', 'pypy')):
        return _PYTHON_INPUT if _python_input(argv[1:]) == '-' else None
    if name not in _SHELLS:
        return None
    options, words = True, iter(argv[1:])
    for word in words:
        if options and word in ('-', '--'):
            options = False
        elif options and word in _SHELL_VALUES:
            next(words, None)
        elif options and word.startswith('-') and not word.startswith('--'):
            if 'c' in word[1:]:
                return None
            if 's' in word[1:]:
                return _SHELL_INPUT
        elif not (options and word.startswith(('--', '+'))):
            return None
    return _SHELL_INPUT


def _writes(argv: list[str], cwd: pathlib.Path) -> list[tuple[str, bool]]:
    """The paths a simple command writes, each with whether it is recursive."""
    name = os.path.basename(argv[0])
    operands = _operands(argv[1:])
    if name in _REMOVING:
        return [(word, True) for word in operands]
    if name in _WRITING or (name in _EDITING and _in_place(argv[1:])):
        return [(word, False) for word in operands]
    if name in _COPYING and operands:
        *sources, destination = operands
        found = [(word, True) for word in sources] if name == 'mv' else []
        target = pathlib.Path(os.path.expanduser(destination))
        if sources and (cwd / target).is_dir():
            found += [(os.path.join(destination,
                                    os.path.basename(source.rstrip('/'))), True)
                      for source in sources]
        else:
            found.append((destination, False))
        return found
    if name == 'git':
        directory, rest = '', argv[1:]
        while rest and rest[0].startswith('-'):
            option = rest.pop(0)
            if option in ('-C', '-c') and rest:
                value = rest.pop(0)
                if option == '-C':
                    directory = os.path.join(directory, value)
        if rest and rest[0] in _GIT_WRITING:
            return [(os.path.join(directory, word), True)
                    for word in _operands(rest[1:])]
    return []


def _watched(words: list[str]) -> list[str]:
    """The command that ``watch`` runs, with these words after its name."""
    found, rest = [], iter(words)
    for word in rest:
        if word in _WATCH_VALUES:
            next(rest, None)
        elif not word.startswith('-') or found:
            found.append(word)
    return [' '.join(found)] if found else []


def _executed(words: list[str]) -> list[str]:
    """The commands that ``find`` runs, with these words after its name."""
    found, inner = [], None
    for word in words:
        if inner is None:
            inner = [] if word in _FIND_EXEC else None
        elif word in (';', '+'):
            found.append(shlex.join(inner))
            inner = None
        else:
            inner.append(word)
    return found + ([shlex.join(inner)] if inner else [])


def _nested(argv: list[str]) -> list[str]:
    """The commands, as text, that ``bash -c``, ``eval`` or ``watch`` runs,
    and those that ``find`` runs with ``-exec`` and the like."""
    name = os.path.basename(argv[0])
    if name == 'eval':
        return [' '.join(argv[1:])]
    if name == _WATCH:
        return _watched(argv[1:])
    if name == 'find':
        return _executed(argv[1:])
    if name in _SHELLS:
        for index, word in enumerate(argv[1:-1], 1):
            if word.startswith('-') and 'c' in word[1:]:
                return [argv[index + 1]]
    return []


def text_actions(text: str) -> set[str]:
    """The commands of the hook's list that a text names as a command
    line."""
    found = set()
    for match in _ACTION_TEXT.finditer(text):
        found.add(LOCK if match.group(1) else match.group(2) or match.group(3))
    return found


class _Reader:
    """Reads a command into its analysis (``analyse``), at a depth of nested
    commands."""

    def __init__(self, root: pathlib.Path, depth: int):
        self.root = root
        self.depth = depth
        self.analysis = Analysis([], set(), [])

    def nested(self, command: str, cwd: pathlib.Path) -> None:
        """Adds what a command that another command runs does."""
        found = self.analysis
        inner = (_analyse(command, cwd, self.root, self.depth +
                          1) if self.depth < _MAX_DEPTH else None)
        if inner is None:
            found.vague.append(command)
            found.actions.update(text_actions(command))
        else:
            found.writes.extend(inner.writes)
            found.actions.update(inner.actions)
            found.vague.extend(inner.vague)

    def stdin(self, argv: list[str], text: str, cwd: pathlib.Path) -> None:
        """Adds what a command runs of a text on its standard input: a
        shell its commands, Python its code (``_stdin_reader``)."""
        reader = _stdin_reader(argv)
        if reader == _SHELL_INPUT:
            self.nested(text, cwd)
        elif reader == _PYTHON_INPUT:
            self.analysis.actions.update(code_actions(text))

    def expansions(self, text: str, documents: list[_HereDocument],
                   cwd: pathlib.Path) -> None:
        """Adds the command substitutions of a command and of the
        here-documents that the shell expands, and what a shell or Python
        runs of a here-document."""
        bodies = [
            body for document in documents
            for body, expanded in zip(document.bodies, document.expanded)
            if expanded
        ]
        for text_or_body in [text, *bodies]:
            for command in _substitutions(text_or_body):
                self.nested(command, cwd)
        for document in documents:
            for simple in _simple_commands(document.line) or ():
                for argv in _argvs(simple.words):
                    for body in document.bodies:
                        self.stdin(argv, body, cwd)

    def simple(self, simple: _Simple, cwd: pathlib.Path) -> pathlib.Path:
        """Adds what a simple command does, and returns the working
        directory after it."""
        candidates = _argvs(simple.words)
        if (len(candidates) == 1 and
                os.path.basename(candidates[0][0]) in ('cd', 'pushd')):
            operands = _operands(candidates[0][1:])
            return pathlib.Path(
                os.path.realpath(
                    cwd / os.path.expanduser(operands[0] if operands else '~')))
        targets = [(target, False) for target in simple.targets]
        for argv in candidates:
            self.analysis.actions.update(_action(argv))
            for command in _nested(argv):
                self.nested(command, cwd)
            for here in simple.here_strings:
                self.stdin(argv, here, cwd)
            targets += _writes(argv, cwd)
        for target, recursive in targets:
            if '$' in target or '`' in target:
                self.analysis.vague.append(' '.join(simple.words +
                                                    simple.targets))
            else:
                self.analysis.writes.append((relative(target, cwd,
                                                      self.root), recursive))
        return cwd


def _analyse(command: str, cwd: pathlib.Path, root: pathlib.Path,
             depth: int) -> Analysis | None:
    """``analyse``, at a depth of nested commands."""
    text, documents = _here_documents(command)
    commands = _simple_commands(text)
    if commands is None:
        return None
    reader = _Reader(root, depth)
    reader.expansions(text, documents, cwd)
    for simple in commands:
        cwd = reader.simple(simple, cwd)
    return reader.analysis


def analyse(command: str, cwd: pathlib.Path,
            root: pathlib.Path) -> Analysis | None:
    """Returns what a Bash command does (module docstring), or None if it
    cannot be split into words."""
    return _analyse(command, cwd, root, 0)
