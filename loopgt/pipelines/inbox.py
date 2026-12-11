"""The inbox: what waits for a person, one entry for each decision.

Unattended tasks do not stop to ask. Where something is a person's to
judge, the task takes the careful default, goes on or ends, and leaves an
entry here: what happened, what waits to be decided, and what holds until
then. The owner reads the entries when there is time, and nothing blocks
on them.

The entries are appended to ``notes/inbox.md`` (``PATH``), which is not
committed: scratch notes of the machine that ran the task, as the rest of
``notes/``. An entry is a section of Markdown::

    ## 2026-12-11T01:02:03Z: toy@worst_ratio

    *   What happened: ...
    *   Waits for you: ...
    *   Until then: ...

Agents write none of it: the pipelines do, from what their checks read.
"""

import datetime
import pathlib

PATH = 'notes/inbox.md'
_HEADING = ('# Inbox\n\nWhat unattended tasks left for a person to decide '
            '(`loopgt/pipelines/inbox.py`). Delete an entry when it is '
            'dealt with.\n')


def add(root: pathlib.Path,
        unit: str,
        happened: str,
        waits: str,
        until: str,
        now: datetime.datetime | None = None) -> pathlib.Path:
    """Appends an entry to the inbox.

    Args:
        root: Repository root.
        unit: The unit that the entry is about.
        happened: What happened.
        waits: What waits for a person's decision.
        until: What holds until then: the default that was taken.
        now: The time of the entry; the present time if None.

    Returns:
        The inbox's file.

    Raises:
        OSError: If the file cannot be written.
    """
    now = now or datetime.datetime.now(datetime.timezone.utc)
    stamp = now.astimezone(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
    path = root / PATH
    path.parent.mkdir(parents=True, exist_ok=True)
    text = path.read_text(encoding='utf-8') if path.exists() else _HEADING
    entry = (f'\n## {stamp}: {unit}\n\n'
             f'*   What happened: {" ".join(happened.split())}\n'
             f'*   Waits for you: {" ".join(waits.split())}\n'
             f'*   Until then: {" ".join(until.split())}\n')
    path.write_text(text.rstrip('\n') + '\n' + entry, encoding='utf-8')
    return path


def entries(root: pathlib.Path) -> list[str]:
    """Returns the headings of the entries that wait, oldest first."""
    try:
        text = (root / PATH).read_text(encoding='utf-8')
    except OSError:
        return []
    return [line[3:].strip() for line in text.splitlines() if line[:3] == '## ']
