"""Certificate checkers for the demo domain: finite two-player games.

Like the Setup, this file is neither in ``FROZEN`` nor sealed yet: it is
listed in ``FROZEN`` after the human review in ``setup_review.md``.

All arithmetic is exact (``fractions.Fraction``). Numbers in a certificate
are JSON integers or strings such as ``"3"`` or ``"-2/7"``; floating-point
numbers are rejected before a checker runs.

Certificate types:

* ``mixed_nash``: ``row_payoff`` and ``col_payoff`` (m x n matrices),
  ``row_strategy`` (length m) and ``col_strategy`` (length n). Valid iff the
  strategies are probability vectors and neither player gains by deviating
  to a pure action. That is equivalent to being a Nash equilibrium.
* ``pure_nash``: the same matrices with ``row_action`` and ``col_action``
  (0-based indices). Valid iff the action pair is a pure Nash equilibrium.
"""

from collections.abc import Mapping
import fractions
import re
from typing import Any

_NUMBER_PATTERN = re.compile(r'-?\d+(/[1-9]\d*)?')

Matrix = list[list[fractions.Fraction]]
Vector = list[fractions.Fraction]


def _number(value: Any) -> fractions.Fraction:
    """Parses an exact rational number.

    Args:
        value: A JSON integer or a string of the form ``p`` or ``p/q``.

    Returns:
        The number as a fraction.

    Raises:
        ValueError: If ``value`` is anything else, including a bool.
    """
    if isinstance(value, bool):
        raise ValueError(f'not a number: {value!r}')
    if isinstance(value, int):
        return fractions.Fraction(value)
    if isinstance(value, str) and _NUMBER_PATTERN.fullmatch(value):
        return fractions.Fraction(value)
    raise ValueError(f'not an exact rational: {value!r}')


def _matrix(raw: Any, name: str) -> Matrix:
    if not isinstance(raw, list) or not raw:
        raise ValueError(f'{name} must be a non-empty list of rows')
    rows = []
    for row in raw:
        if not isinstance(row, list) or not row:
            raise ValueError(f'{name} has an empty or malformed row')
        rows.append([_number(entry) for entry in row])
    if len({len(row) for row in rows}) != 1:
        raise ValueError(f'{name} is not rectangular')
    return rows


def _distribution(raw: Any, size: int, name: str) -> Vector:
    if not isinstance(raw, list) or len(raw) != size:
        raise ValueError(f'{name} must have length {size}')
    probabilities = [_number(entry) for entry in raw]
    if any(p < 0 for p in probabilities):
        raise ValueError(f'{name} has a negative probability')
    if sum(probabilities) != 1:
        raise ValueError(f'{name} sums to {sum(probabilities)}, not 1')
    return probabilities


def _games(data: Mapping[str, Any]) -> tuple[Matrix, Matrix]:
    row_payoff = _matrix(data.get('row_payoff'), 'row_payoff')
    col_payoff = _matrix(data.get('col_payoff'), 'col_payoff')
    if (len(row_payoff) != len(col_payoff) or
            len(row_payoff[0]) != len(col_payoff[0])):
        raise ValueError('row_payoff and col_payoff differ in shape')
    return row_payoff, col_payoff


def _is_nash(row_payoff: Matrix, col_payoff: Matrix, row_strategy: Vector,
             col_strategy: Vector) -> tuple[bool, str]:
    """Checks the pure-deviation inequalities of a strategy profile."""
    num_rows = len(row_payoff)
    num_cols = len(row_payoff[0])
    row_values = [
        sum(row_payoff[i][j] * col_strategy[j]
            for j in range(num_cols))
        for i in range(num_rows)
    ]
    col_values = [
        sum(col_payoff[i][j] * row_strategy[i]
            for i in range(num_rows))
        for j in range(num_cols)
    ]
    row_value = sum(row_strategy[i] * row_values[i] for i in range(num_rows))
    col_value = sum(col_strategy[j] * col_values[j] for j in range(num_cols))
    for i, value in enumerate(row_values):
        if value > row_value:
            return False, (f'row player gains by deviating to action {i}: '
                           f'{value} > {row_value}')
    for j, value in enumerate(col_values):
        if value > col_value:
            return False, (f'column player gains by deviating to action {j}: '
                           f'{value} > {col_value}')
    return True, (f'Nash equilibrium verified exactly; payoffs '
                  f'({row_value}, {col_value})')


def check_mixed_nash(data: Mapping[str, Any]) -> tuple[bool, str]:
    """Checks a ``mixed_nash`` certificate.

    Args:
        data: The ``data`` object of the certificate.

    Returns:
        ``(valid, reason)``.
    """
    try:
        row_payoff, col_payoff = _games(data)
        row_strategy = _distribution(data.get('row_strategy'), len(row_payoff),
                                     'row_strategy')
        col_strategy = _distribution(data.get('col_strategy'),
                                     len(row_payoff[0]), 'col_strategy')
    except ValueError as error:
        return False, str(error)
    return _is_nash(row_payoff, col_payoff, row_strategy, col_strategy)


def _unit_vector(index: Any, size: int, name: str) -> Vector:
    if isinstance(index, bool) or not isinstance(index, int):
        raise ValueError(f'{name} must be an integer index')
    if not 0 <= index < size:
        raise ValueError(f'{name} is out of range')
    return [fractions.Fraction(int(k == index)) for k in range(size)]


def check_pure_nash(data: Mapping[str, Any]) -> tuple[bool, str]:
    """Checks a ``pure_nash`` certificate.

    Args:
        data: The ``data`` object of the certificate.

    Returns:
        ``(valid, reason)``.
    """
    try:
        row_payoff, col_payoff = _games(data)
        row_strategy = _unit_vector(data.get('row_action'), len(row_payoff),
                                    'row_action')
        col_strategy = _unit_vector(data.get('col_action'), len(row_payoff[0]),
                                    'col_action')
    except ValueError as error:
        return False, str(error)
    return _is_nash(row_payoff, col_payoff, row_strategy, col_strategy)


CHECKERS = {
    'mixed_nash': check_mixed_nash,
    'pure_nash': check_pure_nash,
}
