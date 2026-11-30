#!/usr/bin/env python3
"""Claude Code PreToolUse hook: blocks writes to frozen and sealed files.

Reads the hook JSON on stdin. Exit code 2 blocks the tool call and shows the
message on stderr to the agent.

Protected are the files that ``FROZEN`` lists, ``FROZEN`` itself, the files
that ``sealed.lock`` records, the two locks and the hook's own configuration.
The hook blocks:

*   a file tool (Edit, Write, ...) whose file is protected;
*   a Bash command that writes a protected file where the shell shows it: as
    the target of a redirection, of ``tee``, ``sed -i`` or ``perl -i``, of
    ``rm``, ``mv``, ``cp``, ``truncate``, ``touch``, ``chmod`` and the like,
    or of a git command that restores, removes or moves paths. Removing or
    moving a directory that holds a protected file counts too;
*   a Bash command that runs ``freeze lock`` or ``unseal``.

Only the project's own files count. A path is resolved from the command's
working directory, following ``cd``, and a path outside the project is never
protected. A command that only names a protected path passes, such as
``cat``, ``grep`` or a commit message, and so does the text of a
here-document. A command that this hook cannot split into words, such as one
with an unbalanced quote, is judged by its text: blocked if it names a
protected path and has a write-like operation anywhere.

Maintainer sessions: Claude Code that the owner started with
``LOOPGT_MAINTAINER=1``, outside an agent run (neither ``LOOPGT_ROLE`` nor
``LOOPGT_RUN_DIR`` is set), may change the files that ``FROZEN`` lists and
``FROZEN`` itself, and may run ``freeze lock`` (``AGENTS.md``, rule 1).
Sealed files, the locks, the hook's configuration and ``unseal`` stay
blocked. The launcher never passes the variable to an agent
(``loopgt/launcher/agent_env.py``).

The hook is a convenience: a script can write any file. The checks that
count are ``freeze check`` in every run and audit, and CI
(``docs/verification.md``). It is standalone (standard library only) so that
it works before the ``loopgt`` package is importable.
"""

from collections.abc import Mapping
import fnmatch
import json
import os
import pathlib
import re
import shlex
import sys
from typing import NamedTuple

_BLOCK = 2
_ALLOW = 0

MAINTAINER = 'LOOPGT_MAINTAINER'
# Set in every agent run (``loopgt/launcher/runner.py``).
_RUN_VARIABLES = ('LOOPGT_ROLE', 'LOOPGT_RUN_DIR')

_FILE_TOOLS = frozenset({'Edit', 'Write', 'MultiEdit', 'NotebookEdit'})

# Protected in every session: the locks and the hook's configuration.
_ALWAYS = ('frozen.lock', 'sealed.lock', '.claude/hooks/',
           '.claude/settings.json')
_LIST = 'FROZEN'

LOCK = 'lock'
UNSEAL = 'unseal'

_GLOB_CHARS = frozenset('*?[')
_OPERATOR_CHARS = frozenset('();<>|&')
# Redirections that write their target.
_WRITE_REDIRECTIONS = frozenset({'>', '>>', '>|', '&>', '&>>', '<>'})
# Words that run the rest of the line as a command.
_PREFIXES = frozenset(
    {'sudo', 'env', 'command', 'nohup', 'time', 'exec', 'nice', 'xargs'})
_ASSIGNMENT = re.compile(r'[A-Za-z_][A-Za-z0-9_]*=')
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
_HEREDOC = re.compile(r"(?<!<)<<-?(?!<)\s*(['\"]?)([A-Za-z_][A-Za-z0-9_]*)\1")
_MAX_DEPTH = 3

# The judgement by text, for a command that cannot be split into words.
_LOCK_TEXT = re.compile(r'freeze(\.py)?\s+lock|\b(unseal)\b')
_WRITE_TEXT = re.compile(
    r'(>|>>|\btee\b|\bsed\s+-i|\bperl\s+-pi|\bmv\b|\bcp\b|\brm\b'
    r'|\btruncate\b|\bchmod\b|git\s+(checkout|restore|reset|apply))')


class _Analysis(NamedTuple):
    """What a Bash command does, as far as the shell shows it."""

    # Paths written, relative to the project root (None: outside it), each
    # with whether every file below it is written too.
    writes: list[tuple[str | None, bool]]
    # LOCK and UNSEAL, for the commands it runs.
    actions: set[str]
    # Simple commands that write a path this hook cannot resolve.
    vague: list[str]


def is_maintainer(environ: Mapping[str, str]) -> bool:
    """Whether the session is a maintainer session (module docstring)."""
    return (environ.get(MAINTAINER) == '1' and
            not any(environ.get(name) for name in _RUN_VARIABLES))


def _project_root() -> pathlib.Path:
    env_root = os.environ.get('CLAUDE_PROJECT_DIR')
    root = (pathlib.Path(env_root)
            if env_root else pathlib.Path(__file__).resolve().parents[2])
    return pathlib.Path(os.path.realpath(root))


def _frozen_list(root: pathlib.Path) -> list[str]:
    path = root / _LIST
    if not path.is_file():
        return []
    entries = []
    for line in path.read_text(encoding='utf-8').splitlines():
        entry = line.split('#', 1)[0].strip()
        if entry:
            entries.append(entry)
    return entries


def _sealed_files(root: pathlib.Path) -> list[str]:
    """Returns the files recorded in sealed.lock, or nothing if unreadable."""
    try:
        units = json.loads(
            (root / 'sealed.lock').read_text(encoding='utf-8'))['units']
        return [name for unit in units.values() for name in unit['files']]
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        return []


def _protected(root: pathlib.Path, maintainer: bool) -> list[str]:
    entries = list(_ALWAYS) + _sealed_files(root)
    if not maintainer:
        entries += [_LIST] + _frozen_list(root)
    return entries


def _relative(path: str, cwd: pathlib.Path, root: pathlib.Path) -> str | None:
    """Returns ``path`` relative to the root, or None if it is outside."""
    candidate = pathlib.Path(os.path.expanduser(path))
    if not candidate.is_absolute():
        candidate = cwd / candidate
    try:
        relative = pathlib.Path(os.path.realpath(candidate)).relative_to(root)
    except ValueError:
        return None
    text = relative.as_posix()
    return '' if text == '.' else text


def _literal_prefix(pattern: str) -> str:
    return re.split(r'[*?\[]', pattern, maxsplit=1)[0]


def _matches(relative: str, entry: str) -> bool:
    """Whether the file ``relative`` is protected by ``entry``."""
    if entry.endswith('/'):
        return relative.startswith(entry)
    if _GLOB_CHARS & set(entry):
        return fnmatch.fnmatch(relative, entry)
    return relative == entry


def _touches(relative: str, entry: str, recursive: bool) -> bool:
    """Whether writing ``relative`` may change a file that ``entry`` protects.

    ``relative`` may be a glob. With ``recursive``, every file below it is
    written too.
    """
    if _GLOB_CHARS & set(relative):
        prefix = _literal_prefix(relative)
        if entry.endswith('/') or _GLOB_CHARS & set(entry):
            fixed = _literal_prefix(entry)
            return fixed.startswith(prefix) or prefix.startswith(fixed)
        return (fnmatch.fnmatch(entry, relative) or
                (recursive and entry.startswith(prefix)))
    if _matches(relative, entry):
        return True
    if not recursive:
        return False
    return _literal_prefix(entry).startswith(f'{relative}/' if relative else '')


def _mentions(text: str, entry: str) -> bool:
    needle = _literal_prefix(entry).rstrip('/')
    return bool(needle) and needle in text


def _without_heredocs(command: str) -> str:
    """Drops the bodies of here-documents: input, not commands."""
    kept, awaited = [], []
    for line in command.split('\n'):
        if awaited:
            if line.strip() == awaited[0]:
                awaited.pop(0)
            continue
        kept.append(line)
        awaited.extend(match.group(2) for match in _HEREDOC.finditer(line))
    return '\n'.join(kept)


def _simple_commands(command: str) -> list[tuple[list[str], list[str]]] | None:
    """Splits a command into simple commands.

    Returns:
        For each simple command, its words and the targets of the
        redirections that write; None if the command cannot be split.
    """
    text = _without_heredocs(command).replace('\\\n', ' ').replace('\n', ';')
    lexer = shlex.shlex(text, posix=True, punctuation_chars=True)
    lexer.whitespace_split = True
    # A comment then reads as words of a command that writes nothing; as a
    # comment it would run to the end of the whole command.
    lexer.commenters = ''
    try:
        tokens = list(lexer)
    except ValueError:
        return None
    commands, words, targets = [], [], []
    expected = None
    for token in tokens:
        if expected is not None:
            if expected:
                targets.append(token)
            expected = None
        elif token and set(token) <= _OPERATOR_CHARS:
            if '>' in token or '<' in token:
                expected = token in _WRITE_REDIRECTIONS
            else:
                if words or targets:
                    commands.append((words, targets))
                words, targets = [], []
        else:
            words.append(token)
    if words or targets:
        commands.append((words, targets))
    return commands


def _argv(words: list[str]) -> list[str]:
    """Drops variable assignments and prefixes such as ``sudo``."""
    argv = list(words)
    while argv and (_ASSIGNMENT.match(argv[0]) or
                    os.path.basename(argv[0]) in _PREFIXES):
        argv.pop(0)
        while argv and argv[0].startswith('-'):
            argv.pop(0)
    return argv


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


def _action(argv: list[str]) -> str | None:
    """Returns LOCK or UNSEAL if the command runs one, else None."""
    name = os.path.basename(argv[0])
    rest = argv[1:]
    if name.startswith('python'):
        if '-m' in rest:
            module = rest[rest.index('-m') + 1:]
            if not module or module[0].split('.')[0] != 'loopgt':
                return None
            words = (['freeze']
                     if module[0].endswith('.freeze') else []) + module[1:]
        elif rest and os.path.basename(rest[0]) == 'freeze.py':
            words = ['freeze'] + rest[1:]
        else:
            return None
    elif name == 'loopgt':
        words = rest
    elif name == 'freeze.py':
        words = ['freeze'] + rest
    else:
        return None
    operands = _operands(words)
    if operands[:2] == ['freeze', 'lock']:
        return LOCK
    if operands[:1] == ['unseal']:
        return UNSEAL
    return None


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


def _nested(argv: list[str]) -> str | None:
    """The command that ``bash -c`` or ``eval`` runs, if this is one."""
    name = os.path.basename(argv[0])
    if name == 'eval':
        return ' '.join(argv[1:])
    if name in _SHELLS:
        for index, word in enumerate(argv[1:-1], 1):
            if word.startswith('-') and 'c' in word[1:]:
                return argv[index + 1]
    return None


def _add_nested(analysis: _Analysis, nested: str | None, cwd: pathlib.Path,
                root: pathlib.Path, depth: int) -> None:
    """Adds what a command run by ``bash -c`` or ``eval`` does."""
    if nested is None:
        return
    inner = _analyse(nested, cwd, root, depth +
                     1) if depth < _MAX_DEPTH else None
    if inner is None:
        analysis.vague.append(nested)
        analysis.actions.update(LOCK if match.group(2) is None else UNSEAL
                                for match in _LOCK_TEXT.finditer(nested))
    else:
        analysis.writes.extend(inner.writes)
        analysis.actions.update(inner.actions)
        analysis.vague.extend(inner.vague)


def _analyse(command: str,
             cwd: pathlib.Path,
             root: pathlib.Path,
             depth: int = 0) -> _Analysis | None:
    """Returns what a command does, or None if it cannot be split."""
    commands = _simple_commands(command)
    if commands is None:
        return None
    analysis = _Analysis([], set(), [])
    for words, redirected in commands:
        argv = _argv(words)
        targets = [(target, False) for target in redirected]
        if argv:
            if os.path.basename(argv[0]) in ('cd', 'pushd'):
                operands = _operands(argv[1:])
                cwd = pathlib.Path(
                    os.path.realpath(
                        cwd /
                        os.path.expanduser(operands[0] if operands else '~')))
                continue
            action = _action(argv)
            if action:
                analysis.actions.add(action)
            _add_nested(analysis, _nested(argv), cwd, root, depth)
            targets += _writes(argv, cwd)
        for target, recursive in targets:
            if '$' in target or '`' in target:
                analysis.vague.append(' '.join(words + redirected))
            else:
                analysis.writes.append((_relative(target, cwd,
                                                  root), recursive))
    return analysis


def _write_message(maintainer: bool) -> str:
    if maintainer:
        return ('BLOCKED: this writes a sealed file, a lock or the hook\'s '
                'configuration. Only a human may change them, with `unseal` '
                'or `freeze lock`.')
    return ('BLOCKED: this writes a frozen or sealed file, or a lock. Only '
            'a human may change them, or an agent in a maintainer session '
            '(AGENTS.md, rule 1). If one looks wrong, write the issue to '
            'notes/frozen_issues.md and stop.')


def _action_message(action: str) -> str:
    if action == UNSEAL:
        return 'BLOCKED: only a human may run `unseal`.'
    return ('BLOCKED: only a human, or an agent in a maintainer session '
            '(AGENTS.md, rule 1), may run `freeze lock`.')


def _judge_text(command: str, entries: list[str],
                maintainer: bool) -> str | None:
    """Judges a command that cannot be split, by its text alone."""
    for match in _LOCK_TEXT.finditer(command):
        action = LOCK if match.group(2) is None else UNSEAL
        if action == UNSEAL or not maintainer:
            return _action_message(action)
    if _WRITE_TEXT.search(command) and any(
            _mentions(command, entry) for entry in entries):
        return _write_message(maintainer)
    return None


def judge_bash(command: str, cwd: pathlib.Path, root: pathlib.Path,
               maintainer: bool) -> str | None:
    """Returns the message that blocks a Bash command, or None."""
    entries = _protected(root, maintainer)
    analysis = _analyse(command, cwd, root)
    if analysis is None:
        return _judge_text(command, entries, maintainer)
    if UNSEAL in analysis.actions:
        return _action_message(UNSEAL)
    if LOCK in analysis.actions and not maintainer:
        return _action_message(LOCK)
    for relative, recursive in analysis.writes:
        if relative is not None and any(
                _touches(relative, entry, recursive) for entry in entries):
            return _write_message(maintainer)
    for text in analysis.vague:
        if _judge_text(text, entries, maintainer):
            return _write_message(maintainer)
    return None


def main() -> int:
    """Decides whether the pending tool call may run.

    Returns:
        2 to block the call, 0 to allow it.
    """
    try:
        event = json.load(sys.stdin)
    except json.JSONDecodeError:
        return _ALLOW
    tool = event.get('tool_name', '')
    tool_input = event.get('tool_input') or {}
    root = _project_root()
    cwd = pathlib.Path(os.path.realpath(event.get('cwd') or root))
    maintainer = is_maintainer(os.environ)

    message = None
    if tool in _FILE_TOOLS:
        path = tool_input.get('file_path') or tool_input.get('notebook_path')
        relative = _relative(path, cwd, root) if path else None
        if relative is not None and any(
                _matches(relative, entry)
                for entry in _protected(root, maintainer)):
            message = _write_message(maintainer)
    elif tool == 'Bash':
        message = judge_bash(tool_input.get('command', ''), cwd, root,
                             maintainer)
    if message:
        print(message, file=sys.stderr)
        return _BLOCK
    return _ALLOW


if __name__ == '__main__':
    sys.exit(main())
