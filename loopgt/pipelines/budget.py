"""A budget of tokens for one command.

``auto-paper --budget 10M`` stops at the next point where it can stop
cleanly once the agent runs of this command have used ten million tokens,
and the next run of the command goes on from there (``paper``, module
docstring). A small plan can so take a paper in steps that fit its limit.

The agents count their tokens in their own ways (``agent_reports``), and a
token that the model reads from its cache costs far less than one it writes.
So the budget counts weighted tokens, by the prices that Anthropic gives the
counters relative to an input token (``WEIGHTS``): an input token 1, a token
written to the cache 1.25, read from it 0.1, an output token 5. Codex counts
its cached input inside its input, so that part counts as a read. A counter
that none of these names is not counted, and a run that reports none counts
nothing: the budget is a guide, not a meter of the plan.
"""

from collections.abc import Iterable, Mapping
import json
import pathlib
import re

from loopgt.core import paths
from loopgt.launcher import run_record

# The weight of each counter, by the names of Claude Code and Codex.
WEIGHTS = {
    'input_tokens': 1.0,
    'cache_creation_input_tokens': 1.25,
    'cache_write_input_tokens': 1.25,
    'cache_read_input_tokens': 0.1,
    'cached_input_tokens': 0.1,
    'output_tokens': 5.0,
}
# Codex's input counter includes its cached input.
_INSIDE_INPUT = 'cached_input_tokens'
_SIZE = re.compile(r'(\d+(?:\.\d+)?)\s*([kKmM]?)')
_FACTOR = {'': 1, 'k': 1_000, 'm': 1_000_000}


def parse(text: str) -> int:
    """Reads a budget: a number of tokens, with ``k`` or ``M`` for thousands
    or millions, such as ``500k`` or ``10M``.

    Raises:
        ValueError: If it is not one, or not above 0.
    """
    match = _SIZE.fullmatch(text.strip())
    if not match:
        raise ValueError(f'"{text}" is not a number of tokens, such as 10M')
    found = int(float(match.group(1)) * _FACTOR[match.group(2).lower()])
    if found <= 0:
        raise ValueError('a budget is above 0')
    return found


def weighted(tokens: Mapping[str, object]) -> float:
    """The weighted tokens of a run's counters (module docstring)."""

    def count(name: str) -> int:
        value = tokens.get(name)
        return value if isinstance(value, int) and value > 0 else 0

    total = sum(weight * count(name) for name, weight in WEIGHTS.items())
    # Codex's cached input is counted once, as a read, not also as input.
    return total - WEIGHTS['input_tokens'] * min(count(_INSIDE_INPUT),
                                                 count('input_tokens'))


def spent(root: pathlib.Path, run_ids: Iterable[str]) -> float:
    """The weighted tokens of some runs of this machine, by their records in
    ``runs/``; a run without a record or counters counts nothing."""
    total = 0.0
    for run_id in run_ids:
        path = root / paths.RUNS_DIR / run_id / run_record.RECORD_NAME
        try:
            record = json.loads(path.read_text(encoding='utf-8'))
        except (OSError, ValueError):
            continue
        tokens = record.get('token_usage') if isinstance(record, dict) else None
        if isinstance(tokens, dict):
            total += weighted(tokens)
    return total


def show(count: float) -> str:
    """A number of tokens, short: ``12.3M``, ``450k``, ``900``."""
    if count >= 1_000_000:
        return f'{count / 1_000_000:.1f}M'
    if count >= 1_000:
        return f'{count / 1_000:.0f}k'
    return f'{count:.0f}'
