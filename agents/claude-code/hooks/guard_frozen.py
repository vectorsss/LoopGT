#!/usr/bin/env python3
"""Claude Code PreToolUse hook: blocks writes to frozen and sealed files.

Reads the hook JSON on stdin. Exit code 2 blocks the tool call and shows the
message on stderr to the agent.

Protected are the files that ``FROZEN`` lists, ``FROZEN`` itself, the files
that ``sealed.lock`` protects, the two locks and the hook's own
configuration. ``sealed.lock`` protects what ``freeze.protected_files``
(``loopgt/core/freeze.py``) adds for it: the content of every sealed unit,
the review file that each seal names, with its digest or not, and the
material and the review file of every record of evidence in force
(``freeze.record_in_force``), decided from recorded hashes alone. This hook
copies that rule and the core's strict reading of the lock
(``sealed_protection``), and a test compares the copy with the core. If
``sealed.lock`` is missing or does not parse, for example in the middle of a
merge, the hook takes what the committed version protects, so that a broken
lock blocks writes to itself and not the whole session; if that does not
parse either, it protects more, never less (``sealed_files``).

The hook blocks:

*   a file tool (Edit, Write, ...) whose file is protected;
*   a Bash command that writes a protected file where the shell shows it: as
    the target of a redirection, of ``tee``, ``sed -i`` or ``perl -i``, of
    ``rm``, ``mv``, ``cp``, ``truncate``, ``touch``, ``chmod`` and the like,
    or of a git command that restores, removes or moves paths. Removing or
    moving a directory that holds a protected file counts too;
*   a Bash command that runs ``freeze lock``, or one of the owner's commands
    on seals: ``seal``, ``unseal``, ``attest``, ``revoke`` and
    ``migrate-seals``, wherever the shell runs a command: after a reserved
    word such as ``then``, behind a command that runs another such as
    ``timeout 600`` or ``uv run``, and however Python runs the package
    (``_action``).

Only the project's own files count. A path is resolved from the command's
working directory, following ``cd``, and a path outside the project is never
protected. A command that only names a protected path passes, such as
``cat``, ``grep`` or a commit message, and so does the text of a
here-document. A command that this hook cannot split into words, such as one
with an unbalanced quote, is judged by its text: blocked if it names a
protected path and has a write-like operation anywhere, or if it names one
of the commands above.

Maintainer sessions: Claude Code that the owner started with
``LOOPGT_MAINTAINER=1``, outside an agent run (neither ``LOOPGT_ROLE`` nor
``LOOPGT_RUN_DIR`` is set), may change the files that ``FROZEN`` lists and
``FROZEN`` itself, and may run ``freeze lock`` (``AGENTS.md``, rule 1).
What ``sealed.lock`` protects, the locks, the hook's configuration and the
owner's commands on seals stay blocked. The pipelines seal and attest from
their own process, which this hook does not see. The launcher never passes
the variable to an agent (``loopgt/launcher/agent_env.py``).

The hook is a convenience: a script can write any file. The checks that
count are ``freeze check`` in every run and audit, and CI
(``docs/verification.md``). It is standalone (standard library only) so that
it works before the ``loopgt`` package is importable.
"""

from collections.abc import Callable, Mapping
import fnmatch
import hashlib
import json
import os
import pathlib
import re
import shlex
import subprocess
import sys
from typing import NamedTuple

_BLOCK = 2
_ALLOW = 0

MAINTAINER = 'LOOPGT_MAINTAINER'
# Set in every agent run (``loopgt/launcher/runner.py``).
_RUN_VARIABLES = ('LOOPGT_ROLE', 'LOOPGT_RUN_DIR')

_FILE_TOOLS = frozenset({'Edit', 'Write', 'MultiEdit', 'NotebookEdit'})

_LIST = 'FROZEN'
_FROZEN_LOCK = 'frozen.lock'
_SEAL_LOCK = 'sealed.lock'
# Protected in every session: the locks and the hook's configuration.
_ALWAYS = (_FROZEN_LOCK, _SEAL_LOCK, '.claude/hooks/', '.claude/settings.json')

# The commands this hook stops, by the words that run them.
LOCK = 'freeze lock'
UNSEAL = 'unseal'
SEAL = 'seal'
ATTEST = 'attest'
REVOKE = 'revoke'
# Transitional, like the command: it goes once the seals are migrated.
MIGRATE = 'migrate-seals'
# The owner's commands on seals: blocked in every session.
_OWNER_COMMANDS = (UNSEAL, SEAL, ATTEST, REVOKE, MIGRATE)

# How ``sealed.lock`` is read: a copy of ``loopgt/core/freeze.py``'s rule.
_SECTIONS = frozenset({'schema', 'units', 'attestations'})
# Transitional: schema 1, an entry without ``imports`` and the field
# ``calibration`` of an entry are read until the seals are migrated, as the
# core reads them.
_SCHEMAS = (1, 2)
_SCHEMA = 2
_REVOKE_KIND = 'revoke'
_SHA256 = re.compile(r'[0-9a-f]{64}')
# How deep ``sealed.lock`` may nest.
_LOCK_DEPTH = 32
# The type of each field of a unit entry, besides its files and imports.
_ENTRY_FIELDS = {
    'kind': str,
    'domain': str,
    'sealed_at': str,
    'review': dict,
    'derived': dict,
    'calibration': dict,
}
_IGNORED_NAMES = frozenset({'.DS_Store'})
_IGNORED_DIRS = frozenset({'__pycache__'})
# How long the hook waits for git to show a committed lock.
_GIT_SECONDS = 10
# How many committed versions the hook reads for a lock that parses.
_HISTORY = 20

_GLOB_CHARS = frozenset('*?[')
_OPERATOR_CHARS = frozenset('();<>|&')
# Redirections that write their target.
_WRITE_REDIRECTIONS = frozenset({'>', '>>', '>|', '&>', '&>>', '<>'})
# Words of the shell after which a command starts, and commands that run a
# command among their operands, after options, values and durations.
_RESERVED = frozenset(
    {'!', '{', 'then', 'do', 'else', 'elif', 'if', 'while', 'until', 'coproc'})
_PREFIXES = frozenset({
    'sudo', 'doas', 'env', 'command', 'builtin', 'nohup', 'time', 'exec',
    'nice', 'ionice', 'chrt', 'taskset', 'xargs', 'timeout', 'gtimeout',
    'stdbuf', 'caffeinate', 'flock', 'watch', 'uv', 'uvx', 'poetry', 'pipenv',
    'pdm', 'hatch', 'rye', 'pixi', 'conda', 'mamba', 'micromamba'
})
# How many words a prefix may take before its command.
_PREFIX_REACH = 8
_ASSIGNMENT = re.compile(r'[A-Za-z_][A-Za-z0-9_]*=')
_PACKAGE = 'loopgt'
_FREEZE_SCRIPT = 'freeze.py'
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
_HEREDOC = re.compile(r"(?<!<)<<-?(?!<)\s*(['\"]?)([A-Za-z_][A-Za-z0-9_]*)\1")
_MAX_DEPTH = 3

# The judgement by text, for a command that cannot be split into words.
_ACTION_TEXT = re.compile(r'(freeze(?:\.py)?\s+lock)|\b(unseal)\b|'
                          r'(?:\b|(?<=-m))loopgt\s+(seal|attest|revoke|'
                          r'migrate-seals)(?![\w-])')
_WRITE_TEXT = re.compile(
    r'(>|>>|\btee\b|\bsed\s+-i|\bperl\s+-pi|\bmv\b|\bcp\b|\brm\b'
    r'|\btruncate\b|\bchmod\b|git\s+(checkout|restore|reset|apply))')


class _Analysis(NamedTuple):
    """What a Bash command does, as far as the shell shows it."""

    # Paths written, relative to the project root (None: outside it), each
    # with whether every file below it is written too.
    writes: list[tuple[str | None, bool]]
    # The commands this hook stops that it runs: LOCK, UNSEAL and the like.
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
    """The entries of ``FROZEN``; none if it cannot be read."""
    path = root / _LIST
    try:
        lines = path.read_text(encoding='utf-8').splitlines()
    except (OSError, ValueError):
        return []
    entries = []
    for line in lines:
        entry = line.split('#', 1)[0].strip()
        if entry:
            entries.append(entry)
    return entries


def _is_ignored(path: pathlib.Path) -> bool:
    return (path.name in _IGNORED_NAMES or
            any(part in _IGNORED_DIRS for part in path.parts))


def _expand(root: pathlib.Path, entries: list[str]) -> set[str]:
    """The files that entries of ``FROZEN`` name, as ``freeze.expand_entries``
    finds them."""
    files = set()
    for entry in entries:
        if entry.endswith('/'):
            matches = (root / entry).rglob('*')
        elif _GLOB_CHARS & set(entry):
            matches = root.glob(entry)
        else:
            files.add(pathlib.PurePosixPath(entry).as_posix())
            continue
        for match in matches:
            if match.is_file() and not _is_ignored(match):
                files.add(match.relative_to(root).as_posix())
    return files


def _digest(root: pathlib.Path, name: str) -> str | None:
    """The sha256 digest of a file below the root, or None if there is no
    readable file there."""
    path = root / name
    try:
        return (hashlib.sha256(path.read_bytes()).hexdigest()
                if path.is_file() else None)
    except OSError:
        return None


def _is_digest(value: object) -> bool:
    return isinstance(value, str) and _SHA256.fullmatch(value) is not None


def _is_digests(value: object) -> bool:
    return isinstance(value, dict) and all(
        isinstance(name, str) and _is_digest(sha)
        for name, sha in value.items())


def _is_path(value: object) -> bool:
    """Whether a value is a path from the root as the locks record one, as
    ``freeze.is_path`` says."""
    return (isinstance(value, str) and '\\' not in value and
            '\0' not in value and
            all(part not in ('', '.', '..') for part in value.split('/')))


def _is_paths(value: object) -> bool:
    return _is_digests(value) and all(_is_path(name) for name in value)


def _is_text_list(value: object) -> bool:
    return isinstance(value, list) and all(
        isinstance(item, str) for item in value)


def _frozen_locked(root: pathlib.Path) -> dict[str, str]:
    """The locked digest of every file that ``FROZEN`` lists, as
    ``freeze.frozen_locked`` reads it."""
    try:
        locked = json.loads((root / _FROZEN_LOCK).read_text(encoding='utf-8'))
        listed = _expand(root, _frozen_list(root))
    except (OSError, ValueError):
        return {}
    if not _is_digests(locked):
        return {}
    return {name: locked[name] for name in listed if name in locked}


def _is_objects(value: object) -> bool:
    return isinstance(value, dict) and all(
        isinstance(key, str) and isinstance(item, dict)
        for key, item in value.items())


def _nests_within(value: object, limit: int) -> bool:
    """Whether a value read from JSON nests no deeper than a limit."""
    todo = [(value, 1)]
    while todo:
        item, depth = todo.pop()
        if depth > limit:
            return False
        if isinstance(item, dict):
            todo += [(child, depth + 1) for child in item.values()]
        elif isinstance(item, list):
            todo += [(child, depth + 1) for child in item]
    return True


def _names_review(review: object) -> bool:
    """Whether a review names a file and its digest."""
    return isinstance(review, dict) and _is_path(
        review.get('file')) and _is_digest(review.get('sha256'))


def _entry_reads(entry: dict) -> bool:
    """Whether a unit entry has its form, as ``freeze.parse_lock`` reads it.

    A review that names no file or no digest reads, as it does in the core:
    the seal still protects its files and the review file it names
    (``sealed_protection``), and ``freeze check`` reports the review.
    """
    for field in ('files', *(('imports',) if 'imports' in entry else ())):
        if not _is_paths(entry.get(field)):
            return False
    for field, form in _ENTRY_FIELDS.items():
        if field in entry and not isinstance(entry[field], form):
            return False
    return 'relies_on' not in entry or _is_text_list(entry['relies_on'])


def _audit_reads(audit: object) -> bool:
    if not isinstance(audit, dict) or not _is_paths(audit.get('proofs')):
        return False
    proved = audit.get('proved')
    return isinstance(proved, dict) and all(
        _is_text_list(axioms) for axioms in proved.values())


def _record_reads(record: dict) -> bool:
    """Whether a record has the form of one, as ``freeze.parse_lock`` reads
    it."""
    revoke = record.get('kind') == _REVOKE_KIND
    for field in ('kind', 'unit', 'recorded_at',
                  *(('revokes', 'reason') if revoke else ('origin',))):
        if not isinstance(record.get(field), str):
            return False
    if revoke:
        return True
    for field in ('content', 'imports', 'files',
                  *(('migrated_from',) if 'migrated_from' in record else ())):
        if not _is_paths(record.get(field)):
            return False
    review = record.get('review')
    if not _names_review(review) or not isinstance(review.get('run_id'), str):
        return False
    return 'audit' not in record or _audit_reads(record['audit'])


def _parse_lock(text: bytes) -> tuple[dict, dict] | None:
    """Reads ``sealed.lock`` as ``freeze.parse_lock`` does.

    Returns:
        Its units and its records, or None if the core would refuse it: it
        is not JSON, nests deeper than any lock, has a section the core does
        not know, a section of the wrong form or a schema the core does not
        read; a unit entry without ``files`` of path -> sha256 or with
        another field of the wrong type; or a record without the form of
        one.
    """
    try:
        raw = json.loads(text)
    except (ValueError, UnicodeDecodeError, RecursionError):
        return None
    if not _nests_within(raw, _LOCK_DEPTH):
        return None
    if not isinstance(raw, dict) or set(raw) - _SECTIONS:
        return None
    schema = raw.get('schema', 1)
    if (not isinstance(schema, int) or isinstance(schema, bool) or
            schema not in _SCHEMAS):
        return None
    if 'units' not in raw or ('attestations' in raw) != (schema == _SCHEMA):
        return None
    units, records = raw['units'], raw.get('attestations', {})
    if not _is_objects(units) or not _is_objects(records):
        return None
    if not all(_entry_reads(entry) for entry in units.values()):
        return None
    if not all(_record_reads(record) for record in records.values()):
        return None
    return units, records


def _attested(record: dict) -> list[dict[str, str]] | None:
    """The bytes that a record attests, as ``freeze`` reads them: what its
    material imports, its material and its review file."""
    review = record.get('review')
    if not _is_paths(record.get('imports')) or not _is_paths(
            record.get('files')) or not _names_review(review):
        return None
    reviewed = {review['file']: review['sha256']}
    return [record['imports'], record['files'], reviewed]


def _in_force(root: pathlib.Path, units: dict, revoked: set, key: str,
              record: dict, frozen: Callable[[], dict[str, str]]) -> bool:
    """Whether a record is in force, as ``freeze.record_in_force`` says."""
    if not isinstance(record, dict) or record.get(
            'kind') == _REVOKE_KIND or key in revoked:
        return False
    content = record.get('content')
    attested = _attested(record)
    if not _is_digests(content) or not content or attested is None:
        return False
    unit = record.get('unit')
    entry = units.get(unit) if isinstance(unit, str) else None
    if entry is None or entry.get('files') != content:
        locked = frozen()
        if any(locked.get(name) != sha for name, sha in content.items()):
            return False
    return all(
        _digest(root, name) == sha
        for files in attested
        for name, sha in files.items())


def sealed_protection(root: pathlib.Path, text: bytes) -> set[str] | None:
    """Returns the files that a text of ``sealed.lock`` protects.

    They are what ``freeze.protected_files`` adds for it: the files of every
    unit, the review file that every seal names, and the material and the
    review file of every record in force.

    Args:
        root: The project root, whose files decide which records are in
            force.
        text: The content of ``sealed.lock``.

    Returns:
        The paths, from the root; None if the text does not parse.
    """
    found = _parse_lock(text)
    if found is None:
        return None
    units, records = found
    files = set()
    for entry in units.values():
        files.update(entry['files'])
        review = entry.get('review')
        if isinstance(review, dict) and _is_path(review.get('file')):
            files.add(review['file'])
    revoked = {
        record.get('revokes')
        for record in records.values()
        if record.get('kind') == _REVOKE_KIND and
        isinstance(record.get('revokes'), str)
    }
    cache: list[dict[str, str]] = []

    def frozen() -> dict[str, str]:
        if not cache:
            cache.append(_frozen_locked(root))
        return cache[0]

    for key, record in records.items():
        if _in_force(root, units, revoked, key, record, frozen):
            files.update(record['files'])
            files.add(record['review']['file'])
    return files


def _git(root: pathlib.Path, *args: str) -> bytes | None:
    """The output of a git command, or None if it fails."""
    try:
        completed = subprocess.run(['git', *args],
                                   cwd=root,
                                   capture_output=True,
                                   check=False,
                                   timeout=_GIT_SECONDS)
    except (OSError, subprocess.TimeoutExpired):
        return None
    return completed.stdout if completed.returncode == 0 else None


def _committed_lock(root: pathlib.Path, revision: str = 'HEAD') -> bytes | None:
    """A committed ``sealed.lock``; b'' if there is none, None if unknown."""
    listed = _git(root, 'ls-tree', '--name-only', revision, '--', _SEAL_LOCK)
    if listed is None:
        return None
    if not listed.strip():
        return b''
    return _git(root, 'show', f'{revision}:./{_SEAL_LOCK}')


def _named_paths(text: bytes | None) -> set[str]:
    """Every path that a text of ``sealed.lock`` that does not parse names
    as the files, the content or the review file of a unit or a record."""
    try:
        raw = json.loads(text) if text else {}
    except (ValueError, UnicodeDecodeError, RecursionError):
        raw = {}
    found = set()
    for section in ('units', 'attestations'):
        items = raw.get(section) if isinstance(raw, dict) else None
        for item in items.values() if isinstance(items, dict) else ():
            if not isinstance(item, dict):
                continue
            named = [item.get('files'), item.get('content')]
            if isinstance(item.get('review'), dict):
                named.append({item['review'].get('file'): None})
            for value in named:
                if isinstance(value, dict):
                    found.update(name for name in value if _is_path(name))
    return found


def _last_readable(root: pathlib.Path) -> set[str]:
    """What the newest committed ``sealed.lock`` that parses protects."""
    commits = _git(root, 'log', f'-{_HISTORY}', '--format=%H', '--', _SEAL_LOCK)
    for commit in (commits or b'').decode('ascii', 'replace').split():
        text = _committed_lock(root, commit)
        found = sealed_protection(root, text) if text else None
        if found is not None:
            return found
    return set()


def sealed_files(root: pathlib.Path) -> list[str]:
    """Returns the files that ``sealed.lock`` protects (module docstring):
    what ``sealed_protection`` finds in it or, if it is missing or does not
    parse, in the committed version; if neither parses, every path that
    either names (``_named_paths``) and what the newest committed version
    that parses protects (``_last_readable``)."""
    try:
        text = (root / _SEAL_LOCK).read_bytes()
    except OSError:
        text = None
    found = sealed_protection(root, text) if text is not None else None
    if found is not None:
        return sorted(found)
    committed = _committed_lock(root)
    found = sealed_protection(root, committed) if committed else None
    if found is not None:
        return sorted(found)
    found = _named_paths(text)
    if committed != b'':
        # The lock that HEAD holds does not parse, or git does not show it:
        # protect more, never less.
        found |= _named_paths(committed) | _last_readable(root)
    return sorted(found)


def protected(root: pathlib.Path, maintainer: bool) -> list[str]:
    """Returns the entries that protect paths in a session.

    Args:
        root: The project root.
        maintainer: Whether the session is a maintainer session.

    Returns:
        The locks, the hook's configuration and the files that
        ``sealed.lock`` protects; outside a maintainer session also
        ``FROZEN`` and its entries, which may name directories and globs.
    """
    entries = list(_ALWAYS) + sealed_files(root)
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


def _judged(word: str) -> bool:
    """Whether a word names a command that this hook judges."""
    name = os.path.basename(word)
    return not word.startswith('-') and (
        name.startswith(('python', 'pypy')) or
        name in (_PACKAGE, _FREEZE_SCRIPT, 'git', 'eval') or name
        in _REMOVING | _WRITING | _COPYING | _EDITING | _SHELLS | _PREFIXES)


def _argv(words: list[str]) -> list[str]:
    """Returns the command that a simple command runs, without assignments,
    reserved words and prefixes such as ``sudo`` or ``nice -n 5``."""
    argv = list(words)
    while argv:
        if _ASSIGNMENT.match(argv[0]) or argv[0] in _RESERVED:
            argv.pop(0)
        elif argv[0] == 'function':
            del argv[:2]
        elif os.path.basename(argv[0]) in _PREFIXES:
            argv.pop(0)
            found = next(
                (index for index, word in enumerate(argv[:_PREFIX_REACH])
                 if _judged(word)), None)
            if found is not None:
                del argv[:found]
            else:
                while argv and argv[0].startswith('-'):
                    argv.pop(0)
        else:
            break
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


def _python_words(rest: list[str]) -> list[str] | None:
    """The words of the package's command line that Python runs, or None:
    options read as Python reads them, ``-m`` and the values of ``-W`` and
    ``-X`` in their word or the next, then the script (``_script_words``)."""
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
            if value.split('.')[0] != _PACKAGE:
                return None
            return (['freeze']
                    if value.endswith('.freeze') else []) + rest[index:]
    return None


def _action(argv: list[str]) -> str | None:
    """Returns the command of this hook's list that a command runs, if any:
    ``LOCK`` or one of the owner's commands on seals."""
    name = os.path.basename(argv[0])
    rest = argv[1:]
    if name.startswith(('python', 'pypy')):
        words = _python_words(rest)
        if words is None:
            return None
    elif name == _PACKAGE:
        words = rest
    elif name == _FREEZE_SCRIPT:
        words = ['freeze'] + rest
    else:
        return None
    operands = _operands(words)
    if operands[:2] == ['freeze', 'lock']:
        return LOCK
    if operands[:1] and operands[0] in _OWNER_COMMANDS:
        return operands[0]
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


def _text_actions(text: str) -> set[str]:
    """The commands of this hook's list that a text names."""
    found = set()
    for match in _ACTION_TEXT.finditer(text):
        found.add(LOCK if match.group(1) else match.group(2) or match.group(3))
    return found


def _add_nested(analysis: _Analysis, nested: str | None, cwd: pathlib.Path,
                root: pathlib.Path, depth: int) -> None:
    """Adds what a command run by ``bash -c`` or ``eval`` does."""
    if nested is None:
        return
    inner = _analyse(nested, cwd, root, depth +
                     1) if depth < _MAX_DEPTH else None
    if inner is None:
        analysis.vague.append(nested)
        analysis.actions.update(_text_actions(nested))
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
        return ('BLOCKED: this writes a file that sealed.lock protects (a '
                'sealed file, the review of a seal or the file of a record in '
                'force), a lock or the hook\'s configuration. Only the owner '
                'changes them, with the commands on seals or `freeze lock`.')
    return ('BLOCKED: this writes a frozen file, a file that sealed.lock '
            'protects (a sealed file, the review of a seal or the file of a '
            'record in force) or a lock. Only a human may change them, or an '
            'agent in a maintainer session the frozen files (AGENTS.md, rule '
            '1). If one looks wrong, write the issue to '
            'notes/frozen_issues.md and stop.')


def _action_message(action: str) -> str:
    if action == LOCK:
        return ('BLOCKED: only a human, or an agent in a maintainer session '
                '(AGENTS.md, rule 1), may run `freeze lock`.')
    return (f'BLOCKED: only the owner may run `{action}`, in every session '
            '(AGENTS.md, rule 1). The pipelines seal and attest by '
            'themselves.')


def _blocking_action(actions: set[str], maintainer: bool) -> str | None:
    """Returns the message for the first command that the session may not
    run, or None."""
    for action in _OWNER_COMMANDS:
        if action in actions:
            return _action_message(action)
    if LOCK in actions and not maintainer:
        return _action_message(LOCK)
    return None


def _judge_text(command: str, entries: list[str],
                maintainer: bool) -> str | None:
    """Judges a command that cannot be split, by its text alone."""
    message = _blocking_action(_text_actions(command), maintainer)
    if message:
        return message
    if _WRITE_TEXT.search(command) and any(
            _mentions(command, entry) for entry in entries):
        return _write_message(maintainer)
    return None


def judge_bash(command: str, cwd: pathlib.Path, root: pathlib.Path,
               maintainer: bool) -> str | None:
    """Returns the message that blocks a Bash command, or None."""
    entries = protected(root, maintainer)
    analysis = _analyse(command, cwd, root)
    if analysis is None:
        return _judge_text(command, entries, maintainer)
    message = _blocking_action(analysis.actions, maintainer)
    if message:
        return message
    for relative, recursive in analysis.writes:
        if relative is not None and any(
                _touches(relative, entry, recursive) for entry in entries):
            return _write_message(maintainer)
    for text in analysis.vague:
        message = _judge_text(text, entries, maintainer)
        if message:
            return message
    return None


def judge_file(path: str, cwd: pathlib.Path, root: pathlib.Path,
               maintainer: bool) -> str | None:
    """Returns the message that blocks a file tool on a path, or None."""
    relative = _relative(path, cwd, root)
    if relative is not None and any(
            _matches(relative, entry) for entry in protected(root, maintainer)):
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
        if path:
            message = judge_file(path, cwd, root, maintainer)
    elif tool == 'Bash':
        message = judge_bash(tool_input.get('command', ''), cwd, root,
                             maintainer)
    if message:
        print(message, file=sys.stderr)
        return _BLOCK
    return _ALLOW


if __name__ == '__main__':
    sys.exit(main())
