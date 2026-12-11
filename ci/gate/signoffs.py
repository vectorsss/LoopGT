"""A person's sign-off of a result: whose it is to set.

``human_signoff`` in a ``result.json`` names the person who signed the
result off, and the site shows the name (``docs/review_modes.md``). An agent
must not sign for a person, so a pull request or a stage under the strict
rules sets none and changes none (``protected``). It may take one away, which
claims nothing.
"""

import json
import pathlib
import re

from loopgt.core import paths
from ci import git

_FIELD = 'human_signoff'
_RECORD = re.compile(rf'{paths.RESULTS_DIR}/[^/]+/result\.json')


def _signoff(content: bytes) -> object:
    """The sign-off in a record, None if it has none or does not read."""
    try:
        record = json.loads(content)
    except ValueError:
        return None
    return record.get(_FIELD) if isinstance(record, dict) else None


def problems(root: pathlib.Path, base: str, head: str) -> list[str]:
    """Returns the records in which changes under the strict rules set a
    sign-off.

    Args:
        root: Any directory inside the repository.
        base: The commit that the changes started from.
        head: Their last commit.

    Returns:
        Sorted paths.
    """
    found = []
    for path in sorted(git.changed_between(root, base, head)):
        if not _RECORD.fullmatch(path):
            continue
        signed = _signoff(git.show(root, head, path) or b'')
        if signed and signed != _signoff(git.show(root, base, path) or b''):
            found.append(path)
    return found
