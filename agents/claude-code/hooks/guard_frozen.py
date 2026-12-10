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
    on seals: ``seal``, ``unseal``, ``attest`` and ``revoke``, in the forms
    that ``guard_bash`` reads: after a reserved word such as ``then``,
    behind a command that runs another such as ``timeout 600``, ``uv run``
    or ``sudo -u <user>``, in ``bash -c``, ``eval``, ``watch`` and
    ``find -exec``, in a command substitution, in the here-document or
    here-string that a shell or Python reads its commands from, and in the
    ways Python runs the package, ``-m runpy`` and code given with ``-c``
    included.

Only the project's own files count. A path is resolved from the command's
working directory, following ``cd``, and a path outside the project is never
protected. A command that only names a protected path passes, such as
``cat``, ``grep`` or a commit message, and so does the text of a
here-document that no shell or Python runs. A command that this hook cannot
split into words, such as one with an unbalanced quote, is judged by its
text: blocked if it names a protected path and has a write-like operation
anywhere, or if it names one of the commands above. A form that it does not
read runs unseen, as any script can.

Maintainer sessions: Claude Code that the owner started with
``LOOPGT_MAINTAINER=1``, outside an agent run (neither ``LOOPGT_ROLE`` nor
``LOOPGT_RUN_DIR`` is set), may change every file of the project and run
every command, ``freeze lock`` and the commands on seals among them
(``AGENTS.md``, rule 1). The hook then blocks one thing: a write to its
own configuration, which is a copy that ``install.sh`` makes and no agent
edits. What the rule still asks of such a session, the owner's word before
a freeze or a command on a seal, no hook can read: it is the rule's, and
the pull request shows what was done. The pipelines seal from their own
process, which this hook does not see. The launcher never passes the
variable to an agent (``loopgt/launcher/agent_env.py``).

The hook is a convenience: a script can write any file. The checks that
count are ``freeze check`` in every run and audit, and CI
(``docs/verification.md``). It is standalone (standard library only, with
its sibling ``guard_bash.py``) so that it works before the ``loopgt``
package is importable.
"""

from collections.abc import Callable, Mapping
import fnmatch
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys

# Its sibling, wherever Python is started from and however it loads this
# file: the hook is installed as a folder (``agents/claude-code/install.sh``).
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard_bash  # pylint: disable=wrong-import-position

_BLOCK = 2
_ALLOW = 0

MAINTAINER = 'LOOPGT_MAINTAINER'
# Set in every agent run (``loopgt/launcher/runner.py``).
_RUN_VARIABLES = ('LOOPGT_ROLE', 'LOOPGT_RUN_DIR')

_FILE_TOOLS = frozenset({'Edit', 'Write', 'MultiEdit', 'NotebookEdit'})

_LIST = 'FROZEN'
_FROZEN_LOCK = 'frozen.lock'
_SEAL_LOCK = 'sealed.lock'
# Protected in every session: the hook's own configuration.
_ALWAYS = ('.claude/hooks/', '.claude/settings.json')
_LOCKS = (_FROZEN_LOCK, _SEAL_LOCK)

# The commands this hook stops, by the words that run them.
LOCK = guard_bash.LOCK
_OWNER_COMMANDS = guard_bash.OWNER_COMMANDS

# How ``sealed.lock`` is read: a copy of ``loopgt/core/freeze.py``'s rule.
_SECTIONS = frozenset({'schema', 'units', 'attestations'})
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
}
# The field in which a seal of schema 1 recorded the audit of a calibration.
_SCHEMA_1_AUDIT = 'calibration'
_IGNORED_NAMES = frozenset({'.DS_Store'})
_IGNORED_DIRS = frozenset({'__pycache__'})
# How long the hook waits for git to show a committed lock.
_GIT_SECONDS = 10
# How many committed versions the hook reads for a lock that parses.
_HISTORY = 20

_GLOB_CHARS = frozenset('*?[')
# The judgement by text, for a command that cannot be split into words.
_WRITE_TEXT = re.compile(
    r'(>|>>|\btee\b|\bsed\s+-i|\bperl\s+-pi|\bmv\b|\bcp\b|\brm\b'
    r'|\btruncate\b|\bchmod\b|git\s+(checkout|restore|reset|apply))')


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
    for field in ('files', 'imports'):
        if not _is_paths(entry.get(field)):
            return False
    if _SCHEMA_1_AUDIT in entry:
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
        not know or lacks one, a section of the wrong form or a schema the
        core does not read; a unit entry without ``files`` or ``imports`` of
        path -> sha256, with another field of the wrong type or with the
        audit of a calibration; or a record without the form of one.
    """
    try:
        raw = json.loads(text)
    except (ValueError, UnicodeDecodeError, RecursionError):
        return None
    if not _nests_within(raw, _LOCK_DEPTH):
        return None
    if not isinstance(raw, dict) or set(raw) != _SECTIONS:
        return None
    schema = raw['schema']
    if (not isinstance(schema, int) or isinstance(schema, bool) or
            schema != _SCHEMA):
        return None
    units, records = raw['units'], raw['attestations']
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
        The hook's configuration; outside a maintainer session also the
        locks, the files that ``sealed.lock`` protects, and ``FROZEN``
        with its entries, which may name directories and globs.
    """
    entries = list(_ALWAYS)
    if not maintainer:
        entries += [*_LOCKS, *sealed_files(root), _LIST, *_frozen_list(root)]
    return entries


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


def _write_message(maintainer: bool) -> str:
    if maintainer:
        return ('BLOCKED: this writes the hook\'s own configuration, '
                '.claude/hooks/ or .claude/settings.json. It is a copy that '
                'agents/claude-code/install.sh makes: change the source, and '
                'the owner runs the script again.')
    return ('BLOCKED: this writes a frozen file, a file that sealed.lock '
            'protects (a sealed file, the review of a seal or the file of a '
            'record in force), a lock or the hook\'s configuration. Only a '
            'human may change them, or an agent in a maintainer session '
            '(AGENTS.md, rule 1). If one looks wrong, write the issue to '
            'notes/frozen_issues.md and stop.')


def _action_message(action: str) -> str:
    if action == LOCK:
        return ('BLOCKED: only a human, or an agent in a maintainer session '
                '(AGENTS.md, rule 1), may run `freeze lock`.')
    return (f'BLOCKED: only the owner, or an agent in a maintainer session '
            f'at the owner\'s word (AGENTS.md, rule 1), may run `{action}`. '
            'The pipelines seal by themselves.')


def _blocking_action(actions: set[str], maintainer: bool) -> str | None:
    """Returns the message for the first command that the session may not
    run, or None: a maintainer session may run them all."""
    if maintainer:
        return None
    for action in (*_OWNER_COMMANDS, LOCK):
        if action in actions:
            return _action_message(action)
    return None


def _judge_text(command: str, entries: list[str],
                maintainer: bool) -> str | None:
    """Judges a command that cannot be split, by its text alone."""
    message = _blocking_action(guard_bash.text_actions(command), maintainer)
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
    analysis = guard_bash.analyse(command, cwd, root)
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
    relative = guard_bash.relative(path, cwd, root)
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
