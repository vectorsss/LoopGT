"""What Solvers searched without success: reported, never verified.

A Solver that searched without finding what it looked for says so in the
last of the lines that end its run (``agents/prompts/solver.md``)::

    SEARCHED: <range or family>; <method>; <outcome>

The scheduler of the Solvers keeps that line with the attempt
(``loopgt.pipelines.solve``), and two pipelines keep it in the repository,
as entries of one form::

    {"challenge": "<d>@<q>", "side": "upper", "run_id": "<run id>",
     "text": "<the line, without SEARCHED:>"}

*   ``auto-solve`` delivers the entries of its runs with a solution, in the
    solution's result: ``results/<claim>/searched.json``, an object whose
    only key ``searched`` holds the list (``path``). The gate takes the file
    only in the pull request that adds that solution, only about its
    challenge and only from runs that its record of runs has
    (``ci/gate/solution_rules.py``). A pull request of failed attempts
    alone is not accepted.
*   ``auto-paper --auto-solve`` keeps them in the record of the paper,
    under ``searched`` (``paper_runs``).

Nobody checks what an entry says: a line says what an agent reports, not
what is true. The site lists the entries of a challenge on its question's
page as searched without success, reported and not verified. A line is one
line of at most ``MAX_TEXT`` characters; ``none`` says that nothing was
searched, and is not kept (``from_attempts``).
"""

from collections.abc import Iterable, Mapping, Sequence
import json
import pathlib
import re
from typing import Any

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import solutions
from loopgt.records import run_files

FILE_NAME = 'searched.json'
KEY = 'searched'
KEYS = ('challenge', 'side', 'run_id', 'text')
MAX_TEXT = 400
# What a Solver writes when it searched nothing, with or without a period.
NOTHING = 'none'

_RUN_ID = re.compile(r'\d{8}T\d{6}Z-[a-z][a-z_]*-[a-z0-9][a-z0-9-]*-[0-9a-f]+')


class SearchedError(ValueError):
    """A record of what was searched cannot be read."""


def path(claim: str) -> str:
    """Returns the record of a solution's result, from the root."""
    return f'{paths.RESULTS_DIR}/{claim}/{FILE_NAME}'


def is_record(found: str) -> bool:
    """Whether a path, from the root, is the record of a result."""
    parts = found.split('/')
    return (len(parts) == 3 and parts[0] == paths.RESULTS_DIR and
            parts[2] == FILE_NAME)


def is_challenge(name: Any) -> bool:
    """Whether a value names a challenge, ``<domain>@<question>``."""
    if not isinstance(name, str):
        return False
    domain, at, question = name.partition('@')
    return bool(at) and domains.is_valid_name(
        domain) and challenges.is_valid_question(question)


def is_nothing(text: str) -> bool:
    """Whether a line says that nothing was searched."""
    return text.strip().rstrip('.').strip().lower() in ('', NOTHING)


def entry(challenge: str, side: str, run_id: str, text: str) -> dict:
    """Returns an entry, its text on one line and cut to ``MAX_TEXT``."""
    return {
        'challenge': challenge,
        'side': side,
        'run_id': run_id,
        'text': ' '.join(text.split())[:MAX_TEXT],
    }


def from_attempts(challenge: str, attempts: Iterable[Mapping[str,
                                                             Any]]) -> list:
    """Returns the entries of the attempts that searched something.

    Args:
        challenge: The challenge, ``<domain>@<question>``.
        attempts: Attempts of the scheduler (``solve``): each has ``side``,
            ``run_id`` and ``searched``, the line without its key.

    Returns:
        One entry per attempt with a run whose line is not ``none``, in
        their order.
    """
    found = []
    for attempt in attempts:
        text = attempt.get('searched') or ''
        if attempt.get('run_id') and not is_nothing(text):
            found.append(
                entry(challenge, attempt['side'], attempt['run_id'], text))
    return found


def dump(entries: Sequence[Mapping[str, Any]]) -> str:
    """Returns the text of a result's record."""
    return json.dumps({KEY: [dict(found) for found in entries]},
                      indent=2,
                      ensure_ascii=False) + '\n'


def parse(text: str) -> list[dict]:
    """Reads the entries of a result's record.

    Raises:
        SearchedError: If it is not an object whose only key ``searched``
            holds a list of objects.
    """
    try:
        data = json.loads(text)
    except ValueError as error:
        raise SearchedError(f'not JSON: {error}') from error
    found = data.get(KEY) if isinstance(data, dict) else None
    if (not isinstance(data, dict) or set(data) != {KEY} or
            not isinstance(found, list) or
            not all(isinstance(item, dict) for item in found)):
        raise SearchedError(f'must be an object whose only key "{KEY}" holds '
                            'a list of objects')
    return found


def load(file: pathlib.Path) -> tuple[dict, ...]:
    """Returns the entries of a record that has its form; none otherwise."""
    try:
        found = parse(file.read_text(encoding='utf-8'))
    except (OSError, SearchedError):
        return ()
    return () if problems(found) else tuple(found)


def entry_problems(found: Mapping[str, Any]) -> list[str]:
    """Checks the form of one entry (module docstring)."""
    if set(found) != set(KEYS):
        return [f'its keys must be exactly {list(KEYS)}']
    wrong = []
    if not is_challenge(found['challenge']):
        wrong.append('"challenge" is not a challenge, <domain>@<question>')
    if found['side'] not in solutions.SIDES:
        wrong.append(f'"side" must be one of {list(solutions.SIDES)}')
    if not (isinstance(found['run_id'], str) and
            _RUN_ID.fullmatch(found['run_id'])):
        wrong.append('"run_id" is not the id of a run')
    text = found['text']
    if (not isinstance(text, str) or is_nothing(text) or '\n' in text or
            len(text) > MAX_TEXT):
        wrong.append(f'"text" is one line of at most {MAX_TEXT} characters, '
                     f'not "{NOTHING}"')
    else:
        wrong += [
            problem.replace('<text>: ', '')
            for problem in run_files.text_problems('<text>', text)
        ]
    return wrong


def problems(entries: Sequence[Mapping[str, Any]]) -> list[str]:
    """Checks the form of every entry, and that none appears twice."""
    found = []
    seen = []
    for index, item in enumerate(entries):
        found += [
            f'entry {index + 1}: {problem}' for problem in entry_problems(item)
        ]
        if item in seen:
            found.append(f'entry {index + 1}: appears twice')
        seen.append(item)
    return found
