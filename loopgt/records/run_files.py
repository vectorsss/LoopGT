"""The published files of a run: what a unit keeps of each run that made it.

``runs/`` stays on the machine that ran the agents: it holds what the agents
wrote for themselves, downloaded papers among them, and the records of runs
that are not done. A unit's record of runs, ``runs.json`` (``unit_runs``),
keeps one entry per run, without prompt and without output. Next to it the
unit keeps, for each run in that record, a copy of the three files that the
launcher itself writes::

    results/<id>/runs/<run id>/run.json
    results/<id>/runs/<run id>/prompt.md
    results/<id>/runs/<run id>/output.txt
    domains/<d>/runs/<run id>/...

*   ``run.json``: the run's record, with only the keys of ``PUBLISHED_KEYS``:
    not the host of an endpoint, and not which of the owner's credentials a
    bot run found.
*   ``prompt.md``: what the agent was asked.
*   ``output.txt``: its final message, which only a headless run has.

Nothing else of a run is published: not what the agent wrote for itself,
which can be large, someone else's paper or a credential.

Before a file is published (``publish``), a path in the repository becomes
``.``, and so does a path in a throwaway work tree of it, such as the one
each Solver works in (``WORK_TREE_PREFIX``); the home directory becomes
``~``, any other home directory ``~`` too, and a string that looks like a
credential, or that is the value of a variable of the environment named like
one, ``[REDACTED]``. A file longer than
``MAX_BYTES`` keeps its beginning and its end. A file that is already
published stays as it is: a published file never changes.

The pipelines publish the files of every run that they add to a record of
runs (``unit_runs.record_runs``), and commit them with the record. The gate
checks their form, that they are only added, that every new entry of a
record has its ``run.json``, and that no agent writes them
(``ci/gate/run_records.py``); ``status`` checks the form of every published
file in the tree (``tree_problems``).
"""

from collections.abc import Mapping
import dataclasses
import json
import os
import pathlib
import re
from typing import Any

from loopgt.core import paths
from loopgt.launcher import run_record

DIR_NAME = 'runs'
RECORD_NAME = run_record.RECORD_NAME
PROMPT_NAME = run_record.PROMPT_NAME
OUTPUT_NAME = run_record.OUTPUT_NAME
NAMES = (RECORD_NAME, PROMPT_NAME, OUTPUT_NAME)
MAX_BYTES = 256 * 1024
REDACTED = '[REDACTED]'
# The name of the temporary directory of a throwaway work tree, which holds
# the tree as ``tree`` (``seal_solutions.fresh_tree``).
WORK_TREE_PREFIX = 'loopgt-tree-'
# The keys of a run's record that its published copy keeps, in this order.
PUBLISHED_KEYS = ('run_id', 'status', 'role', 'backend', 'backend_version',
                  'model', 'reported_model', 'effort', 'protocol', 'headless',
                  'permission', 'identity', 'base_commit', 'started',
                  'finished', 'exit_code', 'stopped_because', 'parent_run',
                  'reviewed_unit', 'review_kind', 'reviewed_files',
                  'reviewed_imports', 'review_sha256', 'frozen_violations',
                  'user_config_loaded', 'token_usage')

_RUN_ID = re.compile(r'\d{8}T\d{6}Z-[a-z][a-z_]*-[a-z0-9][a-z0-9-]*-[0-9a-f]+')
_UNIT = re.compile(r'(?:(?P<kind>results|domains)/(?P<name>[^/]+))/' +
                   re.escape(DIR_NAME) + r'/(?P<rest>.*)')
# A home directory: of any user, on macOS, Linux and Windows, and as Claude
# Code spells it in the names of its own directories.
_HOME = re.compile(r'(?:/Users|/home)/[A-Za-z0-9._-]+|'
                   r'[A-Za-z]:\\Users\\[^\\\s"]+|'
                   r'-(?:Users|home)-[A-Za-z0-9._]+(?=-)')
_CREDENTIAL = re.compile(
    r'gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|'
    r'sk-ant-[A-Za-z0-9_-]{20,}|sk-(?:proj-)?[A-Za-z0-9_-]{32,}|'
    r'AKIA[0-9A-Z]{16}|AIza[0-9A-Za-z_-]{35}|xox[abprs]-[A-Za-z0-9-]{10,}|'
    r'-----BEGIN [A-Z ]*PRIVATE KEY-----')
_SECRET_NAME = re.compile(r'KEY|TOKEN|SECRET|PASSWORD|CREDENTIAL', re.I)
_WORK_TREE = re.compile('/' + re.escape(WORK_TREE_PREFIX) +
                        r'[A-Za-z0-9_]+/tree(?![A-Za-z0-9_.-])')
# What ends a path in a text, read backwards from a work tree's name.
_PATH_STOP = frozenset(' \t\r\n"\'`<>()[]{}=,;')
_MIN_SECRET = 8
_LEFT_OUT = '\n\n[... {} bytes left out ...]\n\n'


@dataclasses.dataclass(frozen=True)
class Located:
    """A path in a unit's directory of published runs.

    Attributes:
        unit_dir: The unit's directory, ``results/<id>`` or ``domains/<d>``.
        run_id: The run, or '' if the path names none.
        name: The file's name, or '' if the path names none.
        problem: Why the path cannot be a published file, or ''.
    """
    unit_dir: str
    run_id: str = ''
    name: str = ''
    problem: str = ''


def directory(unit_dir: str) -> str:
    """Returns a unit's directory of published runs, from the root."""
    return f'{unit_dir}/{DIR_NAME}'


def path(unit_dir: str, run_id: str, name: str) -> str:
    """Returns where a published file of a run is, from the root."""
    return f'{directory(unit_dir)}/{run_id}/{name}'


def locate(found: str) -> Located | None:
    """Reads a path in a unit's directory of published runs.

    Returns:
        None if the path is not in such a directory; otherwise where it is,
        with a problem if it is not ``<unit>/runs/<run id>/<name>`` with a
        name of ``NAMES``.
    """
    match = _UNIT.fullmatch(found)
    if match is None:
        return None
    unit_dir = f'{match["kind"]}/{match["name"]}'
    parts = match['rest'].split('/')
    if len(parts) != 2 or not _RUN_ID.fullmatch(parts[0]):
        return Located(
            unit_dir,
            problem=f'{found}: {directory(unit_dir)}/ holds a directory per '
            'run, named by the run, and nothing else')
    if parts[1] not in NAMES:
        return Located(unit_dir,
                       parts[0],
                       problem=f'{found}: a run publishes only '
                       f'{", ".join(NAMES)}')
    return Located(unit_dir, parts[0], parts[1])


def _secrets(environ: Mapping[str, str]) -> list[str]:
    """The values of the variables of the environment named like a secret."""
    return sorted(
        {
            value for name, value in environ.items()
            if _SECRET_NAME.search(name) and len(value.strip()) >= _MIN_SECRET
        },
        key=len,
        reverse=True)


def sanitize(text: str, root: pathlib.Path, environ: Mapping[str, str]) -> str:
    """Takes paths of the machine and credentials out of a text (module
    docstring)."""
    for secret in _secrets(environ):
        text = text.replace(secret.strip(), REDACTED)
    text = _CREDENTIAL.sub(REDACTED, text)
    for local, short in ((str(root.resolve()), '.'), (str(root), '.'),
                         (str(pathlib.Path.home()), '~')):
        if len(local) > 1:
            text = text.replace(local, short)
    text = _without_work_trees(text)
    text = _HOME.sub(lambda match: '-~'
                     if match[0].startswith('-') else '~', text)
    return shorten(text)


def _without_work_trees(text: str) -> str:
    """Turns each path in a throwaway work tree into one in ``.``."""
    kept, last = [], 0
    for match in _WORK_TREE.finditer(text):
        start = match.start()
        while start > last and text[start - 1] not in _PATH_STOP:
            start -= 1
        kept += [text[last:start], '.']
        last = match.end()
    return ''.join(kept) + text[last:]


def shorten(text: str, limit: int = MAX_BYTES) -> str:
    """Keeps the beginning and the end of a text longer than ``limit``
    bytes."""
    data = text.encode('utf-8')
    if len(data) <= limit:
        return text
    keep = (limit - len(_LEFT_OUT.format(len(data)).encode('utf-8'))) // 2
    head = data[:keep].decode('utf-8', 'ignore')
    tail = data[-keep:].decode('utf-8', 'ignore')
    left = len(data) - len(head.encode('utf-8')) - len(tail.encode('utf-8'))
    return head + _LEFT_OUT.format(left) + tail


def _published_record(record: Mapping[str, Any]) -> dict:
    """The keys of a run's record that its published copy keeps."""
    return {key: record.get(key) for key in PUBLISHED_KEYS}


def publish(root: pathlib.Path,
            unit_dir: str,
            run_id: str,
            environ: Mapping[str, str] | None = None) -> list[str]:
    """Publishes the files of a run in a unit (module docstring).

    Args:
        root: Repository root.
        unit_dir: The unit's directory, from the root.
        run_id: The run, in ``runs/``.
        environ: The environment whose secrets are taken out. Defaults to
            ``os.environ``.

    Returns:
        The files written, from the root; none for a file that is already
        published or that the run does not have.
    """
    environ = os.environ if environ is None else environ
    source = root / paths.RUNS_DIR / run_id
    written = []
    for name in NAMES:
        target = path(unit_dir, run_id, name)
        if (root / target).exists() or not (source / name).is_file():
            continue
        text = (source / name).read_text(encoding='utf-8', errors='replace')
        if name == RECORD_NAME:
            try:
                record = json.loads(text)
            except ValueError:
                continue
            if not isinstance(record, dict) or record.get('run_id') != run_id:
                continue
            text = json.dumps(
                _published_record(record), indent=2, ensure_ascii=False) + '\n'
        if not text.strip():
            continue
        (root / target).parent.mkdir(parents=True, exist_ok=True)
        (root / target).write_text(sanitize(text, root, environ),
                                   encoding='utf-8')
        written.append(target)
    return written


def problems(found: str, content: bytes) -> list[str]:
    """Checks the form of a published file (module docstring).

    Args:
        found: Its path, from the root.
        content: Its content.

    Returns:
        One message per problem, prefixed with the path.
    """
    where = locate(found)
    if where is None:
        return [f'{found}: not in a directory of published runs']
    if where.problem:
        return [where.problem]
    if len(content) > MAX_BYTES:
        return [f'{found}: {len(content)} bytes; at most {MAX_BYTES}']
    try:
        text = content.decode('utf-8')
    except UnicodeDecodeError:
        return [f'{found}: not UTF-8 text']
    wrong = text_problems(found, text)
    if where.name == RECORD_NAME:
        wrong += _record_problems(found, where.run_id, text)
    return wrong


def text_problems(found: str, text: str) -> list[str]:
    """Checks that a text names no home directory and holds nothing that
    looks like a credential, as ``sanitize`` leaves it."""
    wrong = []
    if _HOME.search(text):
        wrong.append(f'{found}: names a home directory, which '
                     '`run_files.sanitize` shortens to ~')
    if _CREDENTIAL.search(text):
        wrong.append(f'{found}: holds a string that looks like a credential')
    return wrong


def _record_problems(found: str, run_id: str, text: str) -> list[str]:
    """Checks a published ``run.json``."""
    try:
        record = json.loads(text)
    except ValueError:
        return [f'{found}: not JSON']
    if not isinstance(record, dict):
        return [f'{found}: not a JSON object']
    wrong = []
    extra = sorted(set(record) - set(PUBLISHED_KEYS))
    if extra:
        wrong.append(f'{found}: keys that a run does not publish: '
                     f'{", ".join(extra)}')
    if record.get('run_id') != run_id:
        wrong.append(f'{found}: its run_id is {record.get("run_id")!r}, not '
                     f'that of its directory, {run_id}')
    return wrong


def published(root: pathlib.Path, unit_dir: str) -> dict[str, list[str]]:
    """Returns the published files of a unit, by run, names sorted."""
    found: dict[str, list[str]] = {}
    base = root / directory(unit_dir)
    if not base.is_dir():
        return found
    for run in sorted(base.iterdir()):
        if run.is_dir():
            found[run.name] = sorted(file.name for file in run.iterdir())
    return found


def tree_problems(root: pathlib.Path, known: Mapping[str,
                                                     set[str]]) -> list[str]:
    """Checks every published file in the tree.

    Args:
        root: Repository root.
        known: The runs in each unit's record of runs, by the unit's
            directory.

    Returns:
        One message per problem: a file out of form, and a run that its
        unit's record of runs does not have.
    """
    found = []
    for kind in (paths.RESULTS_DIR, paths.DOMAINS_DIR):
        for base in sorted((root / kind).glob(f'*/{DIR_NAME}')):
            unit_dir = base.parent.relative_to(root).as_posix()
            unknown = set()
            for file in sorted(base.rglob('*')):
                if file.is_dir():
                    continue
                name = file.relative_to(root).as_posix()
                found += problems(name, file.read_bytes())
                where = locate(name)
                if (where and not where.problem and
                        where.run_id not in known.get(unit_dir, set())):
                    unknown.add(where.run_id)
            found += [
                f'{directory(unit_dir)}/{run}: {unit_dir}/runs.json has no '
                'entry for this run' for run in sorted(unknown)
            ]
    return found
